import RankTest.Support

/-!
For unit vectors x and y, every plan from y to x has exactly the
energy of the product joint vector. The centred cost on rank-one
marginals therefore coincides with the one-column polar test.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {A : Type*} (C : A → G →ₗ[ℂ] G) [Fintype A] (ε : A → ℝ)

variable [FiniteDimensional ℂ G]

theorem hs_sum (X : G →ₗ[ℂ] G) :
    squareHS X = ∑ i, ‖X (stdOrthonormalBasis ℂ G i)‖^2 := by
  unfold squareHS second
  rw [trace_diagonal (stdOrthonormalBasis ℂ G), Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let b := stdOrthonormalBasis ℂ G
  change (⟪b i, LinearMap.adjoint X (X (b i))⟫_ℂ).re = _
  rw [LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  simp [sq,Complex.mul_re,b]

theorem energy_scale (hc : ∀ a, (C a).IsSymmetric) (z : ℂ) (X : G →ₗ[ℂ] G) :
    energy C ε (z • X) = ‖z‖ ^ 2 * energy C ε X := by
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (squares (hc a) _).1, ← (squares (hc a) X).1, mul_smul_comm,
    smul_mul_assoc, ← smul_sub, hs_sum, hs_sum, mul_left_comm (‖z‖^2), Finset.mul_sum]
  simp only [LinearMap.smul_apply, norm_smul, mul_pow, Finset.mul_sum]

theorem product_total (hc : ∀ a, (C a).IsSymmetric) {x y : G} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) {ι : Type} [Fintype ι] {X : ι → G →ₗ[ℂ] G}
    (hj : Joins X (outer x x) (outer y y)) :
    total C ε X = energy C ε (outer y x) := by
  calc
    _ = ∑ i, ‖⟪x,X i y⟫_ℂ‖^2 * energy C ε (outer y x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (congrArg (energy C ε) (product_direction hx hy hj.1 hj.2 i)).trans
        (energy_scale C ε hc _ _)
    _ = _ := by rw [← Finset.sum_mul,pure_weights hx hy hj.1 hj.2,one_mul]

theorem product_mem {x y : G} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    energy C ε (outer y x) ∈ trials C ε (outer x x) (outer y y) := by
  refine ⟨Unit,inferInstance,fun _ => outer y x,?_,?_⟩
  · simpa [Joins] using outer_marginals hx hy
  · simp [total]

theorem product_cost (hc : ∀ a, (C a).IsSymmetric)
    {x y : G} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    cost C ε (outer x x) (outer y y) = energy C ε (outer y x) := by
  have mem := product_mem C ε hx hy
  apply le_antisymm (csInf_le (trials_bdd C ε hc _ _) mem)
  apply le_csInf ⟨_,mem⟩
  rintro r ⟨ι,inst,X,hX,rfl⟩
  exact (product_total C ε hc hx hy hX).ge

theorem product_centred (hc : ∀ a, (C a).IsSymmetric)
    {x y : G} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    centred C ε (outer x x) (outer y y) = entry C ε x y x y := by
  have hg : commonGram (fun _ : Unit => x) (fun _ => y) :=
    fun _ _ => (normed_inner hx).trans (normed_inner hy).symm
  have hp := energy_gap C ε hc hg
  simp [gap,block] at hp
  rw [centred,product_cost C ε hc hx hy,product_cost C ε hc hx hx,
    product_cost C ε hc hy hy]
  linarith

def PureCost : Prop := ∀ x y : G, ‖x‖ = 1 → ‖y‖ = 1 →
  0 ≤ centred C ε (outer x x) (outer y y)

omit [FiniteDimensional ℂ G] in
theorem scale_diagonal (z : ℂ) (x y : G) :
    entry C ε (z • x) (z • y) (z • x) (z • y) =
      ‖conj z * z‖ ^ 2 * entry C ε x y x y := by
  unfold entry
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  rw [← mul_sub]
  simp only [norm_mul, mul_pow]
  ring

theorem product_criterion (hc : ∀ a, (C a).IsSymmetric) :
    PureCost C ε ↔ Pure C ε := by
  constructor
  · intro h x y hg
    have he : ‖x‖ = ‖y‖ := by
      have hh := congrArg Complex.re hg
      rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hh
      simp [sq,Complex.mul_re] at hh
      nlinarith [norm_nonneg x,norm_nonneg y]
    by_cases hx : x = 0
    · subst x
      have hy : y = 0 := norm_eq_zero.mp (he.symm.trans norm_zero)
      simp [hy,entry]
    let z := (‖x‖:ℂ)⁻¹
    have hs : z ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
    have hx1 : ‖z • x‖ = 1 := norm_smul_inv_norm hx
    have hy1 : ‖z • y‖ = 1 := by rw [norm_smul,← he,← norm_smul,hx1]
    have hp := h _ _ hx1 hy1
    rw [product_centred C ε hc hx1 hy1,scale_diagonal] at hp
    exact nonneg_of_mul_nonneg_right hp (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr (mul_ne_zero (by simpa using hs : conj z ≠ 0) hs)))
  · intro h x y hx hy
    rw [product_centred C ε hc hx hy]
    exact h _ _ ((normed_inner hx).trans (normed_inner hy).symm)

/-- The sufficient direction of the auxiliary-dimension theorem for a
signed family of Hermitian squared commutators. Both sides use the same
real infimum over all finite operator ensembles. -/
theorem pure_cost_to_mixed (hc : ∀ a, (C a).IsSymmetric) (s t : ℕ)
    (ht : max (min s (finrank ℂ G - 1)) (min (2*s) (finrank ℂ G / 2)) ≤ t)
    (hp : PureCost (fun a => copyOp (Fin t) (C a)) ε) :
    Mixed (fun a => copyOp (Fin s) (C a)) ε := by
  have hs := amp_symm C _ hc (copies_amplify C (Fin t))
  exact aux_to_mixed C ε hc s t ht ((product_criterion _ ε hs).mp hp)

/-- In dimensions at most three no auxiliary copies are needed.
Using the original space directly avoids even a one-copy identification. -/
theorem small_dimension (hc : ∀ a, (C a).IsSymmetric) (hd : finrank ℂ G ≤ 3)
    (hp : PureCost C ε) : Mixed C ε := by
  have h := (product_criterion C ε hc).mp hp
  let f := fun (x : G) (_ : Unit) => x
  have ha : Amplifies C C f := by
    constructor <;> intros <;> simp [f]
  have h1 : Level C ε 1 := by
    apply (pure_iff_level C ε hc 1).mp
    intro x y he
    have ha1 := copies_amplify C (Fin 1)
    simp only [ha1.gram, Fintype.sum_unique] at he
    simp only [entry, ha1.obs, Fintype.sum_unique]
    exact h _ _ he
  exact polar_to_mixed C ε hc (suffices_no_plane C ε hc h (amp_realizes C C hc ha)
    (level_half C ε h1 (by omega)))

end PolarTest
