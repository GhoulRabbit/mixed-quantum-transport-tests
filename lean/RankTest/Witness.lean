import RankTest.Reduction
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
One negative direction. Diagonalize the compressed witness rather than
the original observables. The proof allows an arbitrary Hermitian
witness for nonnegativity on its kernel.
-/

open scoped InnerProductSpace ComplexConjugate
open Finset
noncomputable section
namespace PolarTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : Type*} [Fintype A] (B : A → E →ₗ[ℂ] E) (ε : A → ℝ)

def Witness (T : E →ₗ[ℂ] E) : Prop :=
  ∀ x y z w : E, ⟪x,z⟫_ℂ = ⟪y,w⟫_ℂ → ⟪x,T z⟫_ℂ = ⟪y,T w⟫_ℂ →
    0 ≤ entry B ε x y z w

variable [FiniteDimensional ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

def pull (T : E →ₗ[ℂ] E) (V W : F →ₗ[ℂ] E) : F →ₗ[ℂ] F :=
  LinearMap.adjoint V ∘ₗ T ∘ₗ V - LinearMap.adjoint W ∘ₗ T ∘ₗ W

theorem pull_eval (T : E →ₗ[ℂ] E) (V W : F →ₗ[ℂ] E) (x y : F) :
    ⟪x, pull T V W y⟫_ℂ = ⟪V x,T (V y)⟫_ℂ - ⟪W x,T (W y)⟫_ℂ := by
  simp only [pull, LinearMap.sub_apply, LinearMap.comp_apply,
    inner_sub_right, LinearMap.adjoint_inner_right]

theorem pull_symmetric {T : E →ₗ[ℂ] E} (ht : T.IsSymmetric) (V W : F →ₗ[ℂ] E) :
    (pull T V W).IsSymmetric := by
  intro x y
  rw [pull_eval]
  simp only [pull, LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_left,
    LinearMap.adjoint_inner_left, ht _ _]

theorem kernel_suffices (hp : Pure B ε) {T : E →ₗ[ℂ] E} (ht : T.IsSymmetric)
    (hwit : Witness B ε T) : AllTests B ε := by
  intro ι inst v w hg
  let b := EuclideanSpace.basisFun ι ℂ
  obtain ⟨V,W,hv,hw,hg'⟩ := columns_as_maps b hg
  have hs := pull_symmetric ht V W
  let n := Module.finrank ℂ (EuclideanSpace ℂ ι)
  let c := hs.eigenvectorBasis (n := n) rfl
  rw [← hv, ← hw, gap_basis B ε V W b c]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  by_cases hij : i = j
  · subst j
    exact hp _ _ (hg' _ _)
  · apply hwit _ _ _ _ (hg' _ _)
    apply sub_eq_zero.mp
    rw [← pull_eval]
    have he : pull T V W (c j) = (hs.eigenvalues (n := n) rfl j : ℂ) • c j :=
      hs.apply_eigenvectorBasis rfl j
    rw [he, inner_smul_right, c.orthonormal.inner_eq_zero hij, mul_zero]

theorem one_exception (hp : Pure B ε) (a : A) (ha : (B a).IsSymmetric)
    (hpos : ∀ b, b ≠ a → 0 ≤ ε b) : AllTests B ε := by
  apply kernel_suffices B ε hp ha
  intro x y z w _ h
  apply Finset.sum_nonneg
  intro b _
  by_cases hb : b = a
  · subst b
    simp [h]
  · exact mul_nonneg (hpos b hb) (sq_nonneg _)

end PolarTest
