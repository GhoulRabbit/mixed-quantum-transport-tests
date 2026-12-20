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

/-- Lagrange's identity in real coordinates for the four cross pairings.
The symbols u,v,s,t are the complex numbers a*d, c*b, a*b, c*d.
The real part of (a*c)(d*b) is denoted by f. -/
theorem exterior {A B C D u₁ u₂ v₁ v₂ s₁ s₂ t₁ t₂ f : ℝ} :
    (A*B+C*D-2*f)+(s₁^2+s₂^2+t₁^2+t₂^2-u₁^2-u₂^2-v₁^2-v₂^2)
      - (A-C)*(B-D) =
    (A*D-u₁^2-u₂^2+C*B-v₁^2-v₂^2-2*(f-(s₁*t₁+s₂*t₂)))+
      ((s₁-t₁)^2+(s₂-t₂)^2) := by ring

theorem trace_bound {x y u v l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t)
    (hu : x^2 ≤ l*u) (hv : y^2 ≤ l*v)
    (hx : x^2 ≤ l) (hy : y^2 ≤ l) :
    -max (l-t) 0 ≤ x*y + (t/2)*(u+v) := by
  have h₁ : t*(x^2+y^2) ≤ t*(l*(u+v)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) ht
  apply le_of_mul_le_mul_left _ hl
  rcases le_total t l with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*l-(x^2+y^2) by linarith),
      mul_nonneg hl.le (sq_nonneg (x+y))]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (sq_nonneg x) (sq_nonneg y)),
      mul_nonneg hl.le (sq_nonneg (x+y))]

theorem trace_attain {l t x u : ℝ} (hl : t ≤ l) (hx : x^2 = l)
    (hu : u = 1) : x*(-x) + (t/2)*(u+u) = -max (l-t) 0 := by
  rw [max_eq_left (sub_nonneg.mpr hl), hu]
  linarith

theorem exchange_coeff {b r : ℝ} (hb : 1 < b) (hr : 1 < r) :
    (b-1)*((r^2-1)/(4*r*(b-1)))/(r^2-1) = 1/(4*r) ∧
    b*((r^2-1)/(4*r*(b-1)))/(r^2-1) = 1/(4*r)+1/(4*r*(b-1)) := by
  have hr0 : 0 < r := by linarith
  have hb1 : 0 < b-1 := by linarith
  have hr1 : 0 < r^2-1 := by nlinarith
  constructor <;> field_simp <;> ring

theorem rescale_norm {b r : ℝ} (hb : 1 < b) (hr : 1 < r) :
    1 + 4*(1/(4*r*(b-1)))*(r-1/r) = (b-1/r^2)/(b-1) := by
  have hr0 : 0 < r := by linarith
  have hb1 : 0 < b-1 := by linarith
  field_simp
  ring

theorem ambient_norm {r t : ℝ} (hr : 0 < r) (ht : t ≤ r) (ht0 : 0 ≤ t) :
    0 ≤ (r+t)/(4*r) ∧ (r+t)/(4*r) ≤ 1/2 := by
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
end RankWindow
