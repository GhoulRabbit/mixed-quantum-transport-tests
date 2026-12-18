import RankTest.Blocks

/-!
Common-Gram factorization for every operator, including singular ones.
The singular vectors are taken from an eigenbasis of X*X. A zero
singular value contributes a zero column on both sides.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {ι : Type*} [Fintype ι]

theorem split_column (x b : G) :
    outer ((Real.sqrt ‖x‖:ℂ) • b) ((Real.sqrt ‖x‖:ℂ)⁻¹ • x) = outer b x := by
  by_cases hx : x = 0
  · subst x
    ext u
    simp [outer_apply]
  have hs : (Real.sqrt ‖x‖:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (norm_pos_iff.mpr hx)).ne'
  ext u
  rw [outer_apply, outer_apply, inner_smul_left, Complex.conj_ofReal,
    smul_smul, mul_right_comm, mul_inv_cancel₀ hs, one_mul]

theorem split_norm (x b : G) (hb : ‖b‖ = 1) :
    ‖(Real.sqrt ‖x‖:ℂ)⁻¹ • x‖ = ‖(Real.sqrt ‖x‖:ℂ) • b‖ := by
  rw [norm_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hb, mul_one]
  by_cases h : ‖x‖ = 0
  · simp [h]
  have hs : Real.sqrt ‖x‖ ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).ne'
  apply mul_left_cancel₀ hs
  rw [← mul_assoc,mul_inv_cancel₀ hs,one_mul,Real.mul_self_sqrt (norm_nonneg x)]

theorem split_from_basis (X : G →ₗ[ℂ] G) (b : OrthonormalBasis ι ℂ G)
    (ho : ∀ i j, i ≠ j → ⟪X (b i), X (b j)⟫_ℂ = 0) :
    ∃ v w : ι → G, commonGram v w ∧ X = block w v := by
  let v := fun i => (Real.sqrt ‖X (b i)‖:ℂ)⁻¹ • X (b i)
  let w := fun i => (Real.sqrt ‖X (b i)‖:ℂ) • b i
  refine ⟨v,w,?_,?_⟩
  · intro i j
    by_cases h : i = j
    · subst j
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        show ‖v i‖ = ‖w i‖ from split_norm _ _ (b.orthonormal.1 i)]
    · simp only [v,w,inner_smul_left,inner_smul_right,ho i j h,
        b.orthonormal.inner_eq_zero h,mul_zero]
  · ext x
    conv_lhs => rw [← b.sum_repr x]
    simp only [block,w,v,split_column,LinearMap.sum_apply,outer_apply,
      map_sum,map_smul,b.repr_apply_apply]

theorem factor_operator [FiniteDimensional ℂ G] (X : G →ₗ[ℂ] G) :
    ∃ v w : Fin (finrank ℂ G) → G, commonGram v w ∧ X = block w v := by
  have hs := LinearMap.isSymmetric_adjoint_mul_self X
  let n := finrank ℂ G
  let b := hs.eigenvectorBasis (n := n) rfl
  apply split_from_basis X b
  intro i j hij
  have he : LinearMap.adjoint X (X (b j)) = (hs.eigenvalues (n := n) rfl j:ℂ) • b j :=
    hs.apply_eigenvectorBasis rfl j
  rw [← LinearMap.adjoint_inner_right, he, inner_smul_right,
    b.orthonormal.inner_eq_zero hij, mul_zero]

end PolarTest
