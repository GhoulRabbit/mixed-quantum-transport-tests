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

/-- A quantitative near-equality estimate. s is the real part of the mixed moment;
t is the positive square root of the last moment. -/
theorem moment_stability {ι : Type*} (F : Finset ι) (l t s : ι → ℝ) (e : ℝ)
    (hl : ∑ i ∈ F, (l i)^2 ≤ 1+e)
    (ht : ∑ i ∈ F, (t i)^2 ≤ 1+e)
    (hs : 1-e ≤ ∑ i ∈ F, s i)
    (hw : ∀ i ∈ F, s i ≤ l i * t i)
    {j : ι} (hj : j ∈ F) :
    (l j-t j)^2 ≤ 4*e ∧ l j*t j-s j ≤ 2*e := by
  let f (i : ι) := (l i)^2 + (t i)^2 - 2 * s i
  have hu (i) (hi : i ∈ F) : 0 ≤ f i := by
    dsimp [f]
    nlinarith [hw i hi, sq_nonneg (l i - t i)]
  have h := single_le_sum hu hj
  dsimp [f] at h
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  constructor
  · nlinarith [hw j hj]
  · nlinarith [sq_nonneg (l j - t j)]

/-- The imaginary component is controlled by a real mixed moment. -/
theorem imaginary_defect {a b c : ℝ} (h : a^2+b^2 ≤ c^2) :
    b^2 ≤ (c-a)*(c+a) := by nlinarith

/-- A second moment comparison recovers the length at each added node. -/
theorem norm_stability {ι : Type*} (F : Finset ι) (l h : ι → ℝ) (e : ℝ)
    (hl : ∑ i ∈ F, (l i)^2 ≤ 1+e)
    (hh : ∑ i ∈ F, (h i)^2 ≤ 4+e)
    (hs : 2-e ≤ ∑ i ∈ F, l i * h i)
    {j : ι} (hj : j ∈ F) :
    (h j - 2*l j)^2 ≤ 9*e := by
  have he : ∑ i ∈ F, (h i - 2*l i)^2 =
      ∑ i ∈ F, (h i)^2 + 4*∑ i ∈ F, (l i)^2 - 4*∑ i ∈ F, l i*h i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hle : (h j - 2*l j)^2 ≤ ∑ i ∈ F, (h i - 2*l i)^2 :=
    single_le_sum (f := fun i => (h i - 2*l i)^2) (fun i _ => sq_nonneg _) hj
  linarith

/-- Each added node contributes the old scale after whitening. -/
theorem whiten_trace {ι : Type*} (F : Finset ι) (l r : ℝ) (h : (F.card:ℝ)+3 = r) (hr : 0 < r) :
    (3*l + ∑ _i ∈ F, (2*l-2*l+l))/r = l := by
  simp only [sub_self, zero_add, sum_const, nsmul_eq_mul]
  rw [div_eq_iff hr.ne']
  linear_combination l * h

/-- With squared scale sum near one the extra scalar coordinate separates. -/
theorem scalar_gap {r m y e : ℝ} (hr : 1 < r)
    (he : 2*r*e ≤ 1) (hm : 1-e ≤ m) (hy : m/(r-1) ≤ y) :
    1/r + 1/(2*r*(r-1)) ≤ y := by
  apply le_trans _ hy
  have h₀ : 0 < r := by linarith
  have h₁ : 0 < r-1 := by linarith
  have ht : 1/r + 1/(2*r*(r-1)) = ((2*r-1)/(2*r))/(r-1) := by field_simp; ring
  rw [ht, div_le_div_iff_of_pos_right h₁, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hm h₀.le]

end RankWindow
