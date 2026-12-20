import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

open Finset
noncomputable section
namespace RankWindow

/-- A pair obeys the weighted linear constraint, using both budgets jointly. -/
theorem pair_selection {ι : Type*} (F : Finset ι) (ne : F.Nonempty)
    (u w : ι → ℝ) (A : ℝ) (ha : 0 ≤ A)
    (hu : ∑ i ∈ F, u i ≤ F.card) (hw : ∑ i ∈ F, w i ≤ F.card) :
    ∃ i ∈ F, u i + 2*A*w i ≤ 1 + 2*A := by
  by_contra! h
  have hh := sum_lt_sum_of_nonempty ne h
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hh
  nlinarith [mul_le_mul_of_nonneg_left hw ha]

/-- The tangent line bound permits the constant d-4 for all d>8. -/
theorem window_product {u w A : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (ha : 1/2 < A) (hb : A ≤ 1) (hs : u + 2*A*w ≤ 1 + 2*A) :
    0 < 1-(1-A)*u ∧ A*u*w^2 ≤ 1-(1-A)*u := by
  have ha₀ : 0 < A := by linarith
  have hm : u ≤ 1+2*A := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 1-A by linarith),
      mul_pos ha₀ (show 0 < 2*A-1 by linarith)]
  · have he : (2*A*w)^2 ≤ (1+2*A-u)^2 := by
      apply pow_le_pow_left₀ (by positivity) (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left he hu
    have h₂ := mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ 4*A-u by linarith)
    apply le_of_mul_le_mul_left _ (show 0 < 4*A by positivity)
    linarith only [h₁,h₂]

theorem last_step {L u w A B : ℝ}
    (h : L*(1-(1-A)*u) ≤ B*u*w^2)
    (ha : 0 < A) (hb : 0 ≤ B) (hd : 0 < 1-(1-A)*u)
    (hw : A*u*w^2 ≤ 1-(1-A)*u) : L ≤ B/A := by
  rw [le_div_iff₀ ha]
  apply le_of_mul_le_mul_right _ hd
  linarith only [mul_le_mul_of_nonneg_left hw hb, mul_le_mul_of_nonneg_left h ha.le]

/-- For longer windows allow a constant loss in both budgets. -/
theorem joint_selection {ι : Type*} (F : Finset ι) (ne : F.Nonempty)
    (v d : ι → ℝ) (V D : ℝ) (hv : ∀ i ∈ F, 0 ≤ v i) (hd : ∀ i ∈ F, 0 ≤ d i)
    (hV : 0 < V) (hD : 0 < D)
    (sv : ∑ i ∈ F, v i ≤ V) (sd : ∑ i ∈ F, d i ≤ D) :
    ∃ i ∈ F, (F.card:ℝ)*v i ≤ 2*V ∧ (F.card:ℝ)*d i ≤ 2*D := by
  have nc : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr ne
  by_contra! h
  have hh : ∀ i ∈ F, 2*D*V < ((F.card:ℝ)*D)*v i + ((F.card:ℝ)*V)*d i := by
    intro i hi
    by_cases a : (F.card:ℝ)*v i ≤ 2*V
    · linarith only [mul_lt_mul_of_pos_left (h i hi a) hV,
        mul_nonneg (mul_pos nc hD).le (hv i hi)]
    · linarith only [mul_lt_mul_of_pos_left (not_le.mp a) hD,
        mul_nonneg (mul_pos nc hV).le (hd i hi)]
  have hx := sum_lt_sum_of_nonempty ne hh
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at hx
  linarith only [hx, mul_le_mul_of_nonneg_left sv (mul_pos nc hD).le,
    mul_le_mul_of_nonneg_left sd (mul_pos nc hV).le]

end RankWindow
