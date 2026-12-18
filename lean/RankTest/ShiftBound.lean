import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
Sharp shift coefficient. Data are taken in an orthonormal basis starting
with the direction of the distinguished row. x is the first diagonal of D₀,
d gives the remaining diagonal, y is the total squared modulus off diagonal.
The matrix-to-scalar reduction and construction of the row factors are
arguments in the text. These theorems verify the resulting extremum.
-/
open BigOperators
noncomputable section
namespace ShiftBound

def value (e c s t w : ℝ) : ℝ :=
  w + e * (s + t)^2 - 2*c*s*t

theorem first_column (e s t : ℝ) :
    value e (2*(1+e)) s t ((s+t)^2) = (1+e)*(s-t)^2 := by
  unfold value
  ring

theorem first_sharp (e c : ℝ) (hc : 2*(1+e) < c) :
    value e c 1 1 4 < 0 := by
  unfold value
  linarith

def scale (e h : ℝ) := Real.sqrt ((1 + e) / (h * (1 + e*h)))
def cut (e h : ℝ) := e + Real.sqrt ((1+e)*(e + 1/h))

theorem scale_props (e h : ℝ) (he : 0 ≤ e) (hh : 1 ≤ h) :
    0 < scale e h ∧ scale e h ≤ 1 ∧
    h * (1+e*h) * scale e h ^ 2 = 1+e ∧
    cut e h = e + (1+e*h)*scale e h := by
  have hp : 0 < h := by linarith
  have hq : 0 < 1+e*h := by positivity
  have ha : 0 < scale e h := by unfold scale; positivity
  have hb : h * (1+e*h) * scale e h ^ 2 = 1+e := by
    unfold scale
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hu : scale e h ≤ 1 := by
    have hl : 1+e ≤ h*(1+e*h) := by
      have : 0 ≤ e*(h^2 - 1) := mul_nonneg he (by nlinarith)
      nlinarith
    by_contra! hn
    have : 0 < h * (1+e*h) * (scale e h^2-1) :=
      mul_pos (by positivity) (by nlinarith)
    nlinarith
  refine ⟨ha,hu,hb,?_⟩
  have hsq : ((1+e*h)*scale e h)^2 = (1+e)*(e+1/h) := by
    rw [mul_pow]
    unfold scale
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  unfold cut
  rw [← hsq, Real.sqrt_sq (by positivity)]

theorem strictly_decreases (e h k : ℝ) (he : 0 ≤ e) (hh : 0 < h) (hk : h < k) :
    cut e k < cut e h := by
  have hki : 0 < k := lt_trans hh hk
  have hinv : 1/k < 1/h := one_div_lt_one_div_of_lt hh hk
  unfold cut
  apply add_lt_add_left
  exact Real.sqrt_lt_sqrt (by positivity)
    (mul_lt_mul_of_pos_left (add_lt_add_left hinv e) (by positivity))

theorem first_step (e : ℝ) (he : 0 ≤ e) : cut e 1 < 2*(1+e) := by
  have h : (1+e)*(e + 1/(1:ℝ)) = (1+e)^2 := by ring
  unfold cut
  rw [h,Real.sqrt_sq (by positivity)]
  linarith

variable {ι : Type} [Fintype ι]

theorem center_diagonal (u : ℝ) (d : ι → ℝ) :
    (∑ i, (d i - u)^2) =
      (∑ i, d i ^ 2) - 2*u*(∑ i, d i) + (Fintype.card ι : ℝ)*u^2 := by
  calc
    _ = ∑ i, (d i ^ 2 - 2*u*d i + u^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

theorem complete_square (e h a s x t z y : ℝ)
    (ha : h*(1+e*h)*a^2 = 1+e) :
    value e (e+(1+e*h)*a) s (x+t) ((s+x)^2 + z + y) =
      x^2 + (z - 2*(a*s)*t + h*(a*s)^2) + y +
      e*(x+t-h*a*s)^2 + 2*s*(1-a)*x := by
  unfold value
  linear_combination -s^2 * ha

theorem lower (e s x y : ℝ) (d : ι → ℝ)
    (he : 0 ≤ e) (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 1 ≤ (Fintype.card ι : ℝ)) :
    0 ≤ value e (cut e (Fintype.card ι)) s (x+∑ i, d i)
          ((s+x)^2 + (∑ i, d i^2) + y) := by
  obtain ⟨_,hu,ha,hc⟩ := scale_props e _ he hh
  rw [hc, complete_square _ _ _ _ _ _ _ _ ha, ← center_diagonal]
  have hu' := sub_nonneg.mpr hu
  positivity

theorem attain (e h s : ℝ) (he : 0 ≤ e) (hh : 1 ≤ h) :
    value e (cut e h) s (h * scale e h * s)
      (s^2 + h*(scale e h*s)^2) = 0 := by
  obtain ⟨_,_,ha,hc⟩ := scale_props e _ he hh
  rw [hc]
  unfold value
  linear_combination -s^2 * ha

theorem sharp (e h c : ℝ) (he : 0 ≤ e) (hh : 1 ≤ h) (hc : cut e h < c) :
    value e c 1 (h*scale e h*1) (1^2+h*(scale e h*1)^2) < 0 := by
  have hp : 0 < h := by linarith
  have ha := (scale_props e h he hh).1
  have hzero := attain e h 1 he hh
  unfold value at hzero ⊢
  nlinarith [mul_pos (sub_pos.mpr hc) (mul_pos hp ha)]

end ShiftBound