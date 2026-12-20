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

/-- Rank budget used to replicate a fixed-size obstruction. -/
theorem fit_replicas (k R d : ℕ) (hk : k < R) (hR : 3 ≤ R) (hd : R < d) :
    ∃ r N : ℕ, 3 ≤ r ∧ 1 ≤ N ∧ k ≤ (r-1)*N ∧ r*N ≤ R ∧
    (r+1)*N ≤ d ∧ r*(R-k) ≤ 12*R := by
  by_cases hn : R-k < 4
  · refine ⟨R,1,hR,by decide,by simpa using (show k ≤ R-1 by omega),by simp,by simpa,?_⟩
    have h := Nat.mul_le_mul_left R (show R-k ≤ 3 by omega)
    omega
  let N := (R-k)/4
  have hn₀ : 1 ≤ N := by dsimp [N]; omega
  have hn₁ : 4*N ≤ R-k := by dsimp [N]; omega
  have hn₂ : R-k ≤ 8*N := by dsimp [N]; omega
  let t := k/N
  have ht₁ : t*N ≤ k := Nat.div_mul_le_self _ _
  have ht₂ : k < (t+1)*N := by
    rw [Nat.add_mul, Nat.one_mul]
    have hm := Nat.mod_lt k hn₀
    have hx := Nat.mod_add_div k N
    rw [Nat.mul_comm N] at hx
    dsimp [t]
    omega
  let r := max 3 (t+2)
  have hh : r*N ≤ k + 3*N := by
    by_cases h : t+2 ≤ 3
    · dsimp [r]
      rw [max_eq_left h]
      omega
    · dsimp [r]
      rw [max_eq_right (le_of_not_ge h), Nat.add_mul]
      omega
  have h₁ : k ≤ (r-1)*N := by
    have hx : t+1 ≤ r-1 := by dsimp [r]; omega
    exact le_trans ht₂.le (Nat.mul_le_mul_right N hx)
  refine ⟨r,N,by dsimp [r];omega,hn₀,h₁,by omega,?_,?_⟩
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · have hh₀ := Nat.mul_le_mul_left r hn₂
    rw [show r*(8*N) = 8*(r*N) by ring] at hh₀
    omega

/-- A scalar trace penalty absorbs the signed term on all small tests. -/
theorem absorb_trace {N m s b x a q u : ℝ} (hN : 0 < N) (hm : 0 < m) (hs : 0 < s)
    (hb : 0 ≤ b) (hsize : m ≤ s*N)
    (hc : x^2 ≤ m*a) (hq : 0 ≤ q+b/s*x^2) (hu : 0 ≤ u) :
    0 ≤ (q+u)/N+b*a := by
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_right (le_trans (sq_nonneg _) hc) hm
  have he : x^2 ≤ s*N*a := le_trans hc (mul_le_mul_of_nonneg_right hsize ha)
  field_simp at hq ⊢
  rw [le_div_iff₀ hs, zero_mul] at hq
  rw [le_div_iff₀ hN, zero_mul]
  apply nonneg_of_mul_nonneg_right _ hs
  nlinarith [mul_le_mul_of_nonneg_left he hb, mul_nonneg hs.le hu]

/-- The normalized deficit has no N dependence. -/
theorem trial_ratio {N r W : ℝ} (q b : ℝ) (hN : 0 < N) (hr : 0 < r) (hW : 0 < W) :
    (q/N+b/(r*N))/(W/(4*r^2*N)) = 4*r^2*(q+b/r)/W := by
  field_simp
  ring

/-- The two Haar-averaged terms receive the same coefficient. -/
theorem frame_ratio {N : ℝ} (hN : 0 < N) (x y : ℝ) :
    (N+1)*((x+y)/(N*(N+1))) = (x+y)/N := by
  field_simp
  ring

end RankWindow
