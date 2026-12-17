import RankTest.Projection
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
The trace-square test and the dimension obstruction in the last-rank proof.
No restriction on the number of summands other than finiteness is needed.
-/
open BigOperators Matrix
open scoped ComplexConjugate
noncomputable section
namespace LastRank

variable {J K : Type} [Fintype J] [Fintype K]
variable {m r : ℕ}

def energy (T : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∑ a, ∑ b, Complex.normSq (T a b)

theorem energy_nonneg (T : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ energy T := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem energy_zero (T : Matrix (Fin m) (Fin m) ℂ) (h : energy T = 0) : T = 0 := by
  have hr := all_zero (fun a => ∑ b, Complex.normSq (T a b))
    (fun _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) h.le
  ext a b
  exact Complex.normSq_eq_zero.mp
    (all_zero (fun c => Complex.normSq (T a c)) (fun _ => Complex.normSq_nonneg _) (hr a).le b)

theorem trace_square (T : Matrix (Fin m) (Fin m) ℂ) (h : T.IsHermitian) :
    (T * T).trace.re = energy T := by
  change (∑ a, (T * T) a a).re = _
  rw [Complex.re_sum]
  unfold energy
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hc : T b a = conj (T a b) := by
    simpa only [Complex.star_def] using (h.apply b a).symm
  rw [hc, Complex.mul_conj, Complex.ofReal_re]

theorem inactive_vanish (T : K → Matrix (Fin m) (Fin m) ℂ)
    (hh : ∀ k, (T k).IsHermitian) (ht : ∑ k, (T k * T k).trace = 0) :
    ∀ k, T k = 0 := by
  have hr := congrArg Complex.re ht
  rw [Complex.re_sum, Complex.zero_re] at hr
  have hb : ∑ k, energy (T k) = 0 := by
    calc
      _ = ∑ k, (T k * T k).trace.re :=
        Finset.sum_congr rfl (fun k _ => (trace_square (T k) (hh k)).symm)
      _ = 0 := hr
  intro k
  exact energy_zero (T k) (all_zero _ (fun i => energy_nonneg (T i)) hb.le k)

theorem recover_node (w x : J → ℝ)
    (T D : K → Matrix (Fin m) (Fin m) ℂ)
    (hw : ∑ j, w j ^ 2 = 1)
    (hh : ∀ k, (T k).IsHermitian)
    (ht : ∑ k, (T k * T k).trace = 0)
    (hn : (∑ j, w j * x j) + ∑ k, energy (T k) = 2)
    (hd : (∑ j, x j ^ 2) + ∑ k, energy (D k) = 4) :
    (∀ j, x j = 2 * w j) ∧ (∀ k, D k = 0) := by
  have hv : ∑ k, energy (T k) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [inactive_vanish T hh ht k]
    simp [energy]
  rw [hv, add_zero] at hn
  obtain ⟨h1, h2⟩ := diagonal_recovery w x (fun k => energy (D k))
    (fun k => energy_nonneg (D k)) hw hn hd
  exact ⟨h1, fun k => energy_zero _ (h2 k)⟩

theorem gram_dimension (Y : Matrix (Fin r) (Fin m) ℂ)
    (G : Matrix (Fin r) (Fin r) ℂ) (c : ℂ) (hc : c ≠ 0)
    (hg : Function.Injective G.mulVecLin)
    (he : Y * Yᴴ = c • G) : r ≤ m := by
  have hinj : Function.Injective Yᴴ.mulVecLin := by
    intro x y h
    apply hg
    apply (smul_right_injective (Fin r → ℂ) hc)
    have ht := congrArg Y.mulVecLin h
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, he, Matrix.smul_mulVec_assoc] at ht
    exact ht
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

theorem strict_rank_obstruction [Nonempty J] (hlt : m < r)
    (Y : J → Matrix (Fin r) (Fin m) ℂ)
    (G : Matrix (Fin r) (Fin r) ℂ) (w : J → ℝ)
    (hg : Function.Injective G.mulVecLin)
    (hp : ∀ j, 0 < w j)
    (hw : ∑ j, w j ^ 2 = 1)
    (hm : ∀ a b, ∑ j, (w j : ℂ) * (Y j * (Y j)ᴴ) a b = G a b)
    (hn : ∀ a b, ∑ j, Complex.normSq ((Y j * (Y j)ᴴ) a b) ≤ Complex.normSq (G a b)) :
    False := by
  obtain ⟨j⟩ := ‹Nonempty J›
  apply (Nat.not_le.mpr hlt)
  apply gram_dimension (Y j) G (w j : ℂ) (Complex.ofReal_ne_zero.mpr (hp j).ne') hg
  ext a b
  exact complex_concentration w (fun k => (Y k * (Y k)ᴴ) a b)
    (G a b) hw (hm a b) (hn a b) j

end LastRank
