import RankTest.Transport

/-!
Existence of plans for all density operators. A product of the two
spectral decompositions supplies a feasible plan without any assumption
on their ranks or relation between the two eigenbases.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable [FiniteDimensional ℂ G]

def Density (R : G →ₗ[ℂ] G) : Prop :=
  R.IsSymmetric ∧ (∀ x, 0 ≤ (⟪x,R x⟫_ℂ).re) ∧ LinearMap.trace ℂ G R = 1

theorem density_columns {R : G →ₗ[ℂ] G} (h : Density R) :
    ∃ x : Fin (finrank ℂ G) → G, block x x = R ∧ (∑ i, ⟪x i,x i⟫_ℂ) = 1 := by
  let b := h.1.eigenvectorBasis (n := finrank ℂ G) rfl
  let r := h.1.eigenvalues (n := finrank ℂ G) rfl
  have hd (i) : R (b i) = (r i:ℂ) • b i := h.1.apply_eigenvectorBasis rfl i
  have hr (i) : 0 ≤ r i := by
    have hu := h.2.1 (b i)
    rw [hd,inner_smul_right,normed_inner (b.orthonormal.1 i),mul_one,
      Complex.ofReal_re] at hu
    exact hu
  let x := fun i => (Real.sqrt (r i):ℂ) • b i
  have hx : block x x = R := by
    ext u
    conv_rhs => rw [← b.sum_repr u]
    simp only [block,x,sqrt_outer _ _ (hr _),LinearMap.sum_apply,LinearMap.smul_apply,
      outer_apply,map_sum,map_smul,hd,b.repr_apply_apply]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  exact ⟨x,hx,by rw [← block_trace,hx,h.2.2]⟩

theorem product_plan {R S : G →ₗ[ℂ] G} (hR : Density R) (hS : Density S) :
    ∃ X : Fin (finrank ℂ G) × Fin (finrank ℂ G) → G →ₗ[ℂ] G, Joins X R S := by
  obtain ⟨x,hx,tx⟩ := density_columns hR
  obtain ⟨y,hy,ty⟩ := density_columns hS
  have ho (u v : G) : LinearMap.adjoint (outer u v) = outer v u := by
    symm
    exact (LinearMap.eq_adjoint_iff _ _).mpr (outer_flip _ _)
  refine ⟨fun p => outer (y p.2) (x p.1), ?_, ?_⟩
  · simp only [Fintype.sum_prod_type,first,ho,outer_product,← Finset.sum_smul,ty,one_smul]
    exact hx
  · simp only [Fintype.sum_prod_type,second,ho,outer_product]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul,tx,one_smul]
    exact hy

theorem density_test {e : (G →ₗ[ℂ] G) → ℝ} (hm : MixedFor e)
    {R S : G →ₗ[ℂ] G} (hR : Density R) (hS : Density S) :
    0 ≤ centredFor e R S := by
  obtain ⟨X,hX⟩ := product_plan hR hS
  exact hm R S ⟨_,_,inferInstance,X,hX,rfl⟩

/-- The sufficient half of Theorem 1 for all density operators in
spectral coordinates, with the cost defined by finite ensembles. -/
theorem density_sufficient {A I : Type*} [Fintype A] [Fintype I]
    (b : A → OrthonormalBasis I ℂ G) (c p : A → ℝ) (r : A → I → ℝ)
    (hpos : ∀ a, 0 < p a) (s t : ℕ)
    (ht : max (min s (finrank ℂ G - 1)) (min (2*s) (finrank ℂ G / 2)) ≤ t)
    (hp : PureFor (spectralEnergy b (powers c p r) t))
    (R S : PiLp 2 (fun _ : Fin s => G) →ₗ[ℂ] PiLp 2 (fun _ : Fin s => G))
    (hR : Density R) (hS : Density S) :
    0 ≤ centredFor (spectralEnergy b (powers c p r) s) R S :=
  density_test (power_sufficient b c p r hpos s t ht hp) hR hS

end PolarTest
