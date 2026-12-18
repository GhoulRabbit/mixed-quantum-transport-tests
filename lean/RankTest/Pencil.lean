import RankTest.Measurements
import RankTest.Inertia

/-!
The connectedness argument for the half-dimension cutoff. The path
uses real polynomial coefficients. This proof requires no parametrization
of eigenvalues along the path, including at repeated eigenvalues.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {A : Type*} (C : A → G →ₗ[ℂ] G) [Fintype A] (ε : A → ℝ)

def measure (X : G →ₗ[ℂ] G) : A → ℝ :=
  fun a => (LinearMap.trace ℂ G (C a * X)).re

def feasible (X : G →ₗ[ℂ] G) : Prop := X.IsSymmetric ∧ LinearMap.trace ℂ G X = 0

def observed (x : A → ℝ) : Prop := ∃ X, feasible X ∧ measure C X = x

/-- Inertia formulation of a pure test at level k in Section 2. -/
def Level (k : ℕ) : Prop :=
  ∀ X, feasible X → SmallBoth k X → 0 ≤ quad ε (measure C X)

theorem level_mono {k l : ℕ} (hkl : k ≤ l) (h : Level C ε l) :
    Level C ε k := by
  intro X hx hs
  exact h X hx ⟨fun hp => hs.1 (large_mono hkl hp), fun hn => hs.2 (large_mono hkl hn)⟩

theorem level_last [FiniteDimensional ℂ G] {l : ℕ} (h : Level C ε l)
    (hl : finrank ℂ G - 1 ≤ l) (k : ℕ) : Level C ε k := by
  intro X hx _
  exact level_mono C ε hl h X hx (traceless_small hx.2)

theorem level_clamp [FiniteDimensional ℂ G] {k l : ℕ}
    (h : Level C ε l) (hl : min k (finrank ℂ G - 1) ≤ l) : Level C ε k := by
  rcases min_le_iff.mp hl with hk | hk
  · exact level_mono C ε hk h
  · exact level_last C ε h hk _

theorem pencil_negative {x y : A → ℝ}
    (hx : quad ε x < 0) (hy : quad ε y < 0) (ho : (∑ a, ε a * x a * y a) = 0)
    (u v : ℝ) (huv : u ≠ 0 ∨ v ≠ 0) :
    quad ε (fun a => u * x a + v * y a) < 0 := by
  have he : quad ε (fun a => u * x a + v * y a) =
      u^2 * quad ε x + v^2 * quad ε y + (2*u*v) * (∑ a, ε a * x a * y a) := by
    unfold quad
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he, ho, mul_zero, add_zero]
  rcases huv with hu | hv
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hu) hx)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hy.le)
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx.le)
      (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hv) hy)

def pencil (X Y : G →ₗ[ℂ] G) (u v : ℝ) := (u:ℂ) • X + (v:ℂ) • Y

theorem pencil_feasible {X Y : G →ₗ[ℂ] G} (hx : feasible X) (hy : feasible Y)
    (u v : ℝ) : feasible (pencil X Y u v) := by
  refine ⟨(hx.1.smul (Complex.conj_ofReal u)).add (hy.1.smul (Complex.conj_ofReal v)), ?_⟩
  simp [pencil, hx.2, hy.2]

omit [Fintype A] in
theorem pencil_measure (X Y : G →ₗ[ℂ] G) (u v : ℝ) :
    measure C (pencil X Y u v) = fun a => u * measure C X a + v * measure C Y a := by
  funext a
  simp [measure, pencil, mul_add, mul_smul_comm, Complex.mul_re]

theorem level_half [FiniteDimensional ℂ G] {k : ℕ} (h : Level C ε k)
    (hk : finrank ℂ G / 2 ≤ k) : NoPlane ε (observed C) := by
  rintro _ _ ⟨X,hX,rfl⟩ ⟨Y,hY,rfl⟩ hx hy ho
  let P := fun t : ℝ => pencil X Y (1-2*t) (t*(1-t))
  have hc : Continuous fun p : ℝ × G => P p.1 p.2 := by
    have hxc := X.continuous_of_finiteDimensional.comp
      (continuous_snd : Continuous (fun t : ℝ × G => t.2))
    have hyc := Y.continuous_of_finiteDimensional.comp
      (continuous_snd : Continuous (fun t : ℝ × G => t.2))
    simp only [P, pencil, LinearMap.add_apply, LinearMap.smul_apply]
    exact Continuous.add (Continuous.smul (by fun_prop) hxc)
      (Continuous.smul (by fun_prop) hyc)
  have hend : P 1 = -P 0 := by
    norm_num [P,pencil]
  obtain ⟨t,ht⟩ := balanced_on_path k (by omega) P hc hend
  have ht0 : 1-2*t ≠ 0 ∨ t*(1-t) ≠ 0 := by
    by_contra! ht'
    rcases mul_eq_zero.mp ht'.2 with h1|h1 <;> linarith [ht'.1]
  have hh := h (P t) (pencil_feasible hX hY _ _) ht
  unfold P at hh
  rw [pencil_measure] at hh
  exact not_lt_of_ge hh (pencil_negative ε hx hy ho _ _ ht0)

end PolarTest
