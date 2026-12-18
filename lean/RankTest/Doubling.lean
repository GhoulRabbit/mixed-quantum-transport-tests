import RankTest.Polar
import Mathlib.Tactic.LinearCombination

/-!
Pure tests on a direct sum of two copies of the current Hilbert space.
The equal-length pairs are written in components so that the same
argument covers arbitrary auxiliary dimension. The two tests for an
ordered pair of columns control both orientations together.
-/

open scoped InnerProductSpace ComplexConjugate
open Finset
noncomputable section
namespace PolarTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : Type*} [Fintype A] (B : A → E →ₗ[ℂ] E) (ε : A → ℝ)

def TwoCopy : Prop :=
  ∀ x y z w : E, ⟪x,x⟫_ℂ + ⟪y,y⟫_ℂ = ⟪z,z⟫_ℂ + ⟪w,w⟫_ℂ →
    0 ≤ ∑ a, ε a * ‖(⟪x,B a x⟫_ℂ + ⟪y,B a y⟫_ℂ) -
      (⟪z,B a z⟫_ℂ + ⟪w,B a w⟫_ℂ)‖^2

theorem balanced {x y z w : E} (hg : ⟪x,z⟫_ℂ = ⟪y,w⟫_ℂ) :
    ⟪x+z,x+z⟫_ℂ + ⟪y-w,y-w⟫_ℂ = ⟪x-z,x-z⟫_ℂ + ⟪y+w,y+w⟫_ℂ := by
  have hg' : ⟪z,x⟫_ℂ = ⟪w,y⟫_ℂ := by
    rw [← inner_conj_symm, hg, inner_conj_symm]
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, hg, hg']
  ring

theorem balanced_pair (T : E →ₗ[ℂ] E) (x y z w : E) :
    (⟪x+z,T (x+z)⟫_ℂ + ⟪y-w,T (y-w)⟫_ℂ) -
      (⟪x-z,T (x-z)⟫_ℂ + ⟪y+w,T (y+w)⟫_ℂ) =
    2 * ((⟪x,T z⟫_ℂ - ⟪y,T w⟫_ℂ) + (⟪z,T x⟫_ℂ - ⟪w,T y⟫_ℂ)) := by
  linear_combination plus_minus T x z - plus_minus T y w

theorem balanced_pair_I (T : E →ₗ[ℂ] E) (x y z w : E) :
    (⟪x+Complex.I • z,T (x+Complex.I • z)⟫_ℂ +
       ⟪y-Complex.I • w,T (y-Complex.I • w)⟫_ℂ) -
    (⟪x-Complex.I • z,T (x-Complex.I • z)⟫_ℂ +
       ⟪y+Complex.I • w,T (y+Complex.I • w)⟫_ℂ) =
    2 * Complex.I * ((⟪x,T z⟫_ℂ - ⟪y,T w⟫_ℂ) - (⟪z,T x⟫_ℂ - ⟪w,T y⟫_ℂ)) := by
  linear_combination plus_minus_I T x z - plus_minus_I T y w

theorem two_copy_pair (h : TwoCopy B ε) {x y z w : E} (hg : ⟪x,z⟫_ℂ = ⟪y,w⟫_ℂ) :
    0 ≤ entry B ε x y z w + entry B ε z w x y := by
  have hp := h _ _ _ _ (balanced hg)
  have hi := h _ _ _ _ (balanced (x := x) (y := y)
    (z := Complex.I • z) (w := Complex.I • w)
    (by rw [inner_smul_right, inner_smul_right, hg]))
  have hs := add_nonneg hp hi
  rw [← Finset.sum_add_distrib] at hs
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 8 by norm_num)
  unfold entry
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine le_trans hs (le_of_eq (Finset.sum_congr rfl ?_))
  intro a _
  rw [balanced_pair, balanced_pair_I, ← mul_add, polar_norm]
  ring

/-- The upper bound doubling the auxiliary dimension in Section 3. -/
theorem two_copy_suffices (h : TwoCopy B ε) {ι : Type*} {v w : ι → E}
    (hg : commonGram v w) (s : Finset ι) : 0 ≤ gap B ε s v w := by
  have ht : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      (entry B ε (v i) (w i) (v j) (w j) + entry B ε (v j) (w j) (v i) (w i)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => two_copy_pair B ε h (hg i j)
  simp_rw [Finset.sum_add_distrib] at ht
  conv_rhs at ht => rhs; rw [Finset.sum_comm]
  unfold gap
  linarith

end PolarTest
