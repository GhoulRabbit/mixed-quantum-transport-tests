import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open BigOperators
open scoped ComplexConjugate
noncomputable section

/-!
Equality in the second-moment constraints. The index type lists the
summands whose old principal block survives. All sums are finite.
-/
namespace LastRank

variable {J : Type} [Fintype J]

theorem all_zero (f : J → ℝ) (h : ∀ j, 0 ≤ f j) (hz : ∑ j, f j ≤ 0) :
    ∀ j, f j = 0 := by
  have he : ∑ j, f j = 0 := le_antisymm hz (Finset.sum_nonneg fun j _ => h j)
  intro j
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp he j (Finset.mem_univ _)

theorem real_concentration (w x : J → ℝ) (a : ℝ)
    (hw : ∑ j, w j ^ 2 = 1) (hx : ∑ j, w j * x j = a)
    (hb : ∑ j, x j ^ 2 ≤ a ^ 2) : ∀ j, x j = w j * a := by
  have h : ∑ j, (x j - w j * a)^2 ≤ 0 := by
    calc
      _ = ∑ j, (x j ^ 2 - (2 * a) * (w j * x j) + a ^ 2 * w j ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hw, hx]
        linarith
  intro j
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (all_zero _ (fun i => sq_nonneg _) h j))

theorem complex_concentration (w : J → ℝ) (x : J → ℂ) (a : ℂ)
    (hw : ∑ j, w j ^ 2 = 1) (hx : ∑ j, (w j : ℂ) * x j = a)
    (hb : ∑ j, Complex.normSq (x j) ≤ Complex.normSq a) :
    ∀ j, x j = (w j : ℂ) * a := by
  have hr : ∑ j, w j * (x j).re = a.re := by
    simpa [Complex.re_sum, Complex.mul_re] using congrArg Complex.re hx
  have hi : ∑ j, w j * (x j).im = a.im := by
    simpa [Complex.im_sum, Complex.mul_im] using congrArg Complex.im hx
  have h : ∑ j, Complex.normSq (x j - (w j : ℂ) * a) ≤ 0 := by
    calc
      _ = ∑ j, (Complex.normSq (x j) - 2 * a.re * (w j * (x j).re) -
          2 * a.im * (w j * (x j).im) + Complex.normSq a * w j ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      _ ≤ 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hw, hr, hi]
        simp only [Complex.normSq_apply] at hb ⊢
        linarith
  intro j
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (all_zero _ (fun i => Complex.normSq_nonneg _) h j))

theorem no_lost_index (w : J → ℝ) (x : J → ℂ)
    (hp : ∀ j, 0 < w j) (hw : ∑ j, w j ^ 2 = 1)
    (hx : ∑ j, (w j : ℂ) * x j = 1) (hb : ∑ j, Complex.normSq (x j) ≤ 1) :
    ∀ j, x j ≠ 0 := by
  intro j
  have h := complex_concentration w x 1 hw hx (by simpa using hb) j
  rw [h, mul_one]
  exact Complex.ofReal_ne_zero.mpr (hp j).ne'

theorem diagonal_recovery {K : Type} [Fintype K] (w x : J → ℝ) (s : K → ℝ)
    (hs : ∀ k, 0 ≤ s k) (hw : ∑ j, w j ^ 2 = 1) (hx : ∑ j, w j * x j = 2)
    (hb : (∑ j, x j ^ 2) + (∑ k, s k) = 4) :
    (∀ j, x j = 2 * w j) ∧ (∀ k, s k = 0) := by
  have hh : ∑ j, x j ^ 2 ≤ (2 : ℝ) ^ 2 := by
    have hi : 0 ≤ ∑ k, s k := Finset.sum_nonneg (fun k _ => hs k)
    linarith
  have hd := real_concentration w x 2 hw hx hh
  refine ⟨fun j => (hd j).trans (mul_comm _ _), all_zero _ hs ?_⟩
  have he : ∑ j, x j ^ 2 = 4 := by
    calc
      _ = ∑ j, (4 : ℝ) * w j ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hd j]
        ring
      _ = 4 := by rw [← Finset.mul_sum, hw, mul_one]
  linarith

end LastRank
