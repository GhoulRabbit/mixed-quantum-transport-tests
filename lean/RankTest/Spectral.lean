import RankTest.PureCost

/-!
Spectral form of an observable. The entries of a commutator with
a diagonal operator are multiplied by the corresponding difference
of eigenvalues. The formula respects every auxiliary multiplicity.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {I : Type*} [Fintype I]

theorem square_in_basis [FiniteDimensional ℂ G] (b : OrthonormalBasis I ℂ G)
    (X : G →ₗ[ℂ] G) :
    squareHS X = ∑ j, ∑ i, ‖⟪b i, X (b j)⟫_ℂ‖^2 := by
  unfold squareHS
  rw [trace_diagonal b, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [b.sum_sq_norm_inner]
  change (⟪b j,LinearMap.adjoint X (X (b j))⟫_ℂ).re = _
  rw [LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  simp [sq,Complex.mul_re]

theorem diagonal_cost [FiniteDimensional ℂ G] (b : OrthonormalBasis I ℂ G)
    (r : I → ℝ) {T : G →ₗ[ℂ] G} (hs : T.IsSymmetric)
    (hd : ∀ i, T (b i) = (r i:ℂ) • b i) (X : G →ₗ[ℂ] G) :
    observable T X = ∑ j, ∑ i, (r i - r j)^2 * ‖⟪b i,X (b j)⟫_ℂ‖^2 := by
  rw [← (squares hs X).1,square_in_basis b]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  change ‖⟪b i,T (X (b j)) - X (T (b j))⟫_ℂ‖^2 = _
  rw [inner_sub_right, ← hs, hd i, hd j, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal,← sub_mul, ← Complex.ofReal_sub, norm_mul, mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]

def lifted (s : ℕ) (b : OrthonormalBasis I ℂ G) :
    OrthonormalBasis (Σ _ : Fin s, I) ℂ (PiLp 2 (fun _ : Fin s => G)) :=
  Pi.orthonormalBasis (fun _ : Fin s => b)

theorem lifted_eigen (s : ℕ) (b : OrthonormalBasis I ℂ G)
    (r : I → ℝ) {T : G →ₗ[ℂ] G} (hd : ∀ i, T (b i) = (r i:ℂ) • b i)
    (i : Σ _ : Fin s, I) :
    copyOp (Fin s) T (lifted s b i) = (r i.2 : ℂ) • lifted s b i := by
  ext j
  unfold lifted
  rw [Pi.orthonormalBasis_apply]
  change T ((Pi.single i.1 (b i.2) : Fin s → G) j) = (r i.2 : ℂ) • ((Pi.single i.1 (b i.2) : Fin s → G) j)
  by_cases h : j = i.1
  · subst j
    simpa only [Pi.single_eq_same] using hd i.2
  · rw [Pi.single_eq_of_ne h,map_zero,smul_zero]

theorem copy_symmetric (s : ℕ) {T : G →ₗ[ℂ] G} (hs : T.IsSymmetric) :
    (copyOp (Fin s) T).IsSymmetric :=
  amp_symm (fun _ : Unit => T) _ (fun _ => hs)
    (copies_amplify (fun _ : Unit => T) (Fin s)) ()

theorem copied_cost [FiniteDimensional ℂ G] (s : ℕ) (b : OrthonormalBasis I ℂ G)
    (r : I → ℝ) {T : G →ₗ[ℂ] G} (hs : T.IsSymmetric)
    (hd : ∀ i, T (b i) = (r i:ℂ) • b i)
    (X : PiLp 2 (fun _ : Fin s => G) →ₗ[ℂ] PiLp 2 (fun _ : Fin s => G)) :
    observable (copyOp (Fin s) T) X =
    ∑ j, ∑ i, (r i.2 - r j.2)^2 * ‖⟪lifted s b i, X (lifted s b j)⟫_ℂ‖^2 :=
  diagonal_cost (lifted s b) (fun i => r i.2) (copy_symmetric s hs)
    (lifted_eigen s b r hd) X

end PolarTest
