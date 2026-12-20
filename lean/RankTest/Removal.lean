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

/-- The stationary rank-deletion inequality, with the quadratic evaluation
in the deleted direction denoted by q. -/
theorem remove_one {L M a u q : ℝ}
    (h : -M * (1 - 2*a*u+a^2) ≤ -L + 2*L*a*u + a^2*q) :
    (L-M)*(1-2*a*u) ≤ a^2*(q+M) := by
  linarith

theorem remove_compare {L M a u q y : ℝ}
    (h : -M * (1 - 2*a*u+a^2) ≤ -L + 2*L*a*u + a^2*q)
    (ha : 0 ≤ a) (hu : a ≤ u) (hy : u^2 ≤ y)
    (hgap : M ≤ L) (hM : 0 ≤ M) (hq : 0 ≤ q) :
    (L-M)*(1-2*y) ≤ y*(q+M) := by
  have h₁ : a*u ≤ y := by nlinarith
  have h₂ : a^2 ≤ y := by nlinarith
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith : 1-2*y ≤ 1-2*a*u)
    (sub_nonneg.mpr hgap)) <| (remove_one h).trans
    (mul_le_mul_of_nonneg_right h₂ (by linarith))

/-- The least singular direction gives a telescoping estimate. -/
theorem telescope_step {L M q j : ℝ} (hj : 2 < j)
    (h : (L-M)*(1-2*(1/j)) ≤ (1/j)*(q+M)) (hq : q ≤ 1) :
    (1 + L)/(j-1) ≤ (1+M)/(j-2) := by
  have j0 : 0 < j := by linarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  field_simp at h
  rw [div_le_div_iff_of_pos_right j0] at h
  linarith

/-- A short spectral window makes a single increment small even if the
chosen direction and the eigenbasis of P are far apart. -/
theorem local_step {L M q d H V : ℝ} (hd : 16 ≤ d)
    (h : (L-M)*(1-2*(4/d)) ≤ (4/d)*(q+M))
    (hgap : M ≤ L) (hV : M ≤ V) (hq : q ≤ H) :
    L-M ≤ 8/d*(V+H) := by
  have d0 : 0 < d := by linarith
  field_simp at h ⊢
  rw [div_le_div_iff_of_pos_right d0] at h
  rw [le_div_iff₀ d0]
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hgap)]

/-- Add all rank increments; L is the terminal loss. -/
theorem add_steps {k n : ℕ} (x : ℕ → ℝ) (A : ℝ)
    (base : x k = 0)
    (step : ∀ i : ℕ, i < n → x (k+i+1) - x (k+i) ≤ A) :
    x (k+n) ≤ (n : ℝ)*A := by
  induction n with
  | zero => simp [base]
  | succ n ih =>
    specialize ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have h := step n (Nat.lt_succ_self _)
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith

theorem absorb_steps {L d H n : ℝ} (hd : 0 < d) (hn : 16*n ≤ d)
    (hl : 0 ≤ L) (h : L ≤ n*(8/d*(L+H))) :
    L ≤ 16*n*H/d := by
  field_simp at h ⊢
  rw [le_div_iff₀ hd] at h ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) hl]

/-- For the complementary range even a unit loss is small enough. -/
theorem wide_window {n h d : ℝ} (hd : 0 < d) (hn : d ≤ 16*n)
    (hh : n ≤ h) : 1 ≤ 16^3*n*h^2/d^3 := by
  have hn0 : 0 < n := by linarith
  rw [le_div_iff₀ (by positivity), one_mul]
  calc
    d^3 ≤ (16*n)^3 := by gcongr
    _ = 16^3*n*n^2 := by ring
    _ ≤ 16^3*n*h^2 := by gcongr

end RankWindow
