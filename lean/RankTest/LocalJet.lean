import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

open Matrix
open scoped ComplexConjugate
noncomputable section
namespace RankWindow

theorem minor_zero (M : Matrix (Fin 3) (Fin 3) ℂ) (h : M.rank ≤ 2) : M.det = 0 := by
  by_contra hm
  have u : IsUnit M := (isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hm)
  rw [rank_of_isUnit M u] at h
  norm_num at h

/-- Inactive scalar compression of the rescaled second jet. -/
theorem inactive_entry (t c : ℂ)
    (h : Matrix.rank !![(0:ℂ), -c, -t; c, t - conj t, 0; conj t, 0, 0] ≤ 2) :
    t = conj t := by
  have e := minor_zero _ h
  rw [Matrix.det_fin_three] at e
  simp at e
  by_cases ht : t = 0
  · simp [ht]
  have hc : conj t ≠ 0 := by simpa using ht
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show t * (t - conj t) = 0 from ?_)).resolve_left ht
  apply (mul_eq_zero.mp (show t * (t - conj t) * conj t = 0 from ?_)).resolve_right hc
  simpa [mul_assoc, or_assoc] using e

/-- In a basis starting at the unit derivative b, the pivot rows
(1,b),(2,b),(1,i), i perpendicular to b. -/
theorem transverse_entry (u x y d c : ℂ)
    (h : Matrix.rank !![(-1:ℂ), u, d; 0, 1, y; 0, x, c] ≤ 2) :
    c = x*y := by
  have e := minor_zero _ h
  rw [Matrix.det_fin_three] at e
  simp at e
  linear_combination -e

/-- Replacing the third pivot row by (0,i) recovers the remaining
row as soon as a transverse component x is nonzero. -/
theorem longitudinal_entry (z x y c d : ℂ)
    (ht : c = x * conj z) (hx : x ≠ 0)
    (h : Matrix.rank !![(-1:ℂ), z - conj z, d; 0, 1, y; -x, -c, 0] ≤ 2) :
    d = z*y := by
  have e := minor_zero _ h
  rw [Matrix.det_fin_three] at e
  rw [ht] at e
  simp at e
  have g : x*(d-z*y) = 0 := by
    linear_combination e
  exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left hx)

end RankWindow
