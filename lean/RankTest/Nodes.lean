import RankTest.Rigidity

/-!
Combining the two moment comparisons at the nodes with the mixed-coordinate
identities. The rows of Y have length m, the target G has size r.
-/
open BigOperators Matrix
noncomputable section
namespace LastRank

variable {J K : Type} [Fintype J] [Fintype K]
variable {m r : ℕ}

/-- A diagonal block is either old, or measured against a normalized old
derivative orthogonal to the new coordinate. -/
def CoordinateTest (w : J → ℝ) (x : J → ℝ) (D : K → Matrix (Fin m) (Fin m) ℂ)
    (a : ℝ) : Prop :=
    ((∀ j, x j = w j * a) ∧ (∀ k, D k = 0)) ∨
    (a = 2 ∧ ∃ T : K → Matrix (Fin m) (Fin m) ℂ,
       (∀ k, (T k).IsHermitian) ∧
       (∑ k, (T k * T k).trace = 0) ∧
       ((∑ j, w j * x j) + ∑ k, energy (T k) = 2) ∧
       ((∑ j, x j ^ 2) + ∑ k, energy (D k) = 4))

theorem recover_coordinate (w x : J → ℝ) (D : K → Matrix (Fin m) (Fin m) ℂ)
    (a : ℝ) (hw : ∑ j, w j ^ 2 = 1) (hh : CoordinateTest w x D a) :
    (∀ j, x j = w j * a) ∧ (∀ k, D k = 0) := by
  rcases hh with h | ⟨ha,T,ht,hs,hn,hd⟩
  · exact h
  · obtain ⟨h1,h2⟩ := recover_node w x T D hw ht hs hn hd
    exact ⟨fun j => by rw [ha, h1, mul_comm], h2⟩

/-- Last step of the separation argument. The two traces used for each
coordinate pair are the products of blocks (aa,ba) and (aa,bb). Here x
is the list of active diagonal Gram entries, and s is the target diagonal.
The definitions of D and T retain the inactive summands as full matrices. -/
theorem node_moments_impossible [Nonempty J] (hlt : m < r)
    (Y : J → Matrix (Fin r) (Fin m) ℂ)
    (G : Matrix (Fin r) (Fin r) ℂ) (w : J → ℝ)
    (D : K → Fin r → Fin r → Matrix (Fin m) (Fin m) ℂ)
    (x : Fin r → J → ℝ) (s : Fin r → ℝ)
    (hg : Function.Injective G.mulVecLin) (hp : ∀ j, 0 < w j)
    (hw : ∑ j, w j ^ 2 = 1) (hs : ∀ a, 0 < s a)
    (hu : ∀ a, CoordinateTest w (x a) (fun k => D k a a) (s a))
    (hm : ∀ a b, (∑ j, (x a j : ℂ) * (Y j * (Y j)ᴴ) b a) +
             (∑ k, (D k a a * D k b a).trace) = (s a : ℂ) * G b a)
    (hn : ∀ a b, (∑ j, Complex.normSq ((Y j * (Y j)ᴴ) b a)) +
             (∑ k, (D k a a * D k b b).trace.re) = Complex.normSq (G b a)) :
    False := by
  have hv := fun a => recover_coordinate w (x a) (fun k => D k a a) (s a) hw (hu a)
  apply strict_rank_obstruction hlt Y G w hg hp hw
  · intro b a
    have h1 := hm a b
    have hz (k : K) : D k a a = 0 := (hv a).2 k
    simp only [hz, zero_mul, Matrix.trace_zero, Finset.sum_const_zero, add_zero] at h1
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hs a).ne')
    rw [← h1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [(hv a).1 j, Complex.ofReal_mul]
    ring
  · intro b a
    have hz (k : K) : D k a a = 0 := (hv a).2 k
    have h2 := hn a b
    simp only [hz, zero_mul, Matrix.trace_zero, Complex.zero_re, Finset.sum_const_zero,
      add_zero] at h2
    exact h2.le

end LastRank
