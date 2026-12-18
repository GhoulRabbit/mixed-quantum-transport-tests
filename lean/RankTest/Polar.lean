import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
An entry of the signed sum of squared compressed matrix coefficients.
All vectors live in a complex inner product space. No choice of basis or
normalization is imposed here. For a Hermitian family, the diagonal test
is precisely the homogeneous one-column polar condition.
-/

open scoped InnerProductSpace ComplexConjugate
open Finset
noncomputable section
namespace PolarTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : Type*} [Fintype A] (B : A → E →ₗ[ℂ] E) (ε : A → ℝ)

def entry (x y z w : E) : ℝ :=
  ∑ a, ε a * ‖⟪x, B a z⟫_ℂ - ⟪y, B a w⟫_ℂ‖ ^ 2

def Pure : Prop := ∀ x y : E, ⟪x,x⟫_ℂ = ⟪y,y⟫_ℂ → 0 ≤ entry B ε x y x y

def commonGram {ι : Type*} (v w : ι → E) : Prop :=
  ∀ i j, ⟪v i,v j⟫_ℂ = ⟪w i,w j⟫_ℂ

def gap {ι : Type*} (s : Finset ι) (v w : ι → E) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, entry B ε (v i) (w i) (v j) (w j)

/-- All the tests are homogeneous. Restricting the array to a subset
of indices gives the corresponding test with fewer columns. -/
def Tests (ι : Type*) (k : ℕ) : Prop :=
  ∀ (s : Finset ι), s.card ≤ k → ∀ v w : ι → E, commonGram v w → 0 ≤ gap B ε s v w

theorem pure_of_tests {ι : Type*} (i : ι) {k : ℕ} (hk : 1 ≤ k)
    (h : Tests B ε ι k) : Pure B ε := by
  intro x y hxy
  have ht := h {i} (by simpa) (fun _ => x) (fun _ => y) (fun _ _ => hxy)
  simpa [gap] using ht

theorem polar_norm (a b : ℂ) :
    ‖2 * (a + b)‖ ^ 2 + ‖2 * Complex.I * (a - b)‖ ^ 2 =
      8 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have n2 : ‖(2:ℂ)‖ = 2 := by norm_num
  simp only [norm_mul, Complex.norm_I, n2, mul_one, mul_pow]
  rw [Complex.sq_norm (a + b), Complex.sq_norm (a - b), Complex.normSq_add,
    Complex.normSq_sub, Complex.sq_norm a, Complex.sq_norm b]
  ring

theorem plus_minus (T : E →ₗ[ℂ] E) (u v : E) :
    ⟪u+v, T (u+v)⟫_ℂ - ⟪u-v, T (u-v)⟫_ℂ =
      2 * (⟪u,T v⟫_ℂ + ⟪v,T u⟫_ℂ) := by
  simp only [map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right]
  ring

theorem plus_minus_I (T : E →ₗ[ℂ] E) (u v : E) :
    ⟪u+Complex.I • v, T (u+Complex.I • v)⟫_ℂ -
        ⟪u-Complex.I • v, T (u-Complex.I • v)⟫_ℂ =
      2 * Complex.I * (⟪u,T v⟫_ℂ - ⟪v,T u⟫_ℂ) := by
  rw [plus_minus, map_smul, inner_smul_left, inner_smul_right, Complex.conj_I]
  ring

theorem equal_length {u v : E} (h : ⟪u,v⟫_ℂ = 0) :
    ⟪u+v,u+v⟫_ℂ = ⟪u-v,u-v⟫_ℂ := by
  simp [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    h, inner_eq_zero_symm.mp h]

/-- Both orientations occur in the sum. Pairing them avoids assuming
that the observables are self-adjoint. -/
theorem cross_nonneg (h : Pure B ε) {u v : E} (huv : ⟪u,v⟫_ℂ = 0) :
    0 ≤ ∑ a, ε a * (‖⟪u,B a v⟫_ℂ‖^2 + ‖⟪v,B a u⟫_ℂ‖^2) := by
  have hp := h _ _ (equal_length huv)
  have hi := h _ _ (equal_length (u := u) (v := Complex.I • v)
    (by rw [inner_smul_right, huv, mul_zero]))
  have hs := add_nonneg hp hi
  unfold entry at hs
  rw [← Finset.sum_add_distrib] at hs
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 8 by norm_num)
  rw [Finset.mul_sum]
  refine le_trans hs (le_of_eq (Finset.sum_congr rfl ?_))
  intro a _
  rw [plus_minus, plus_minus_I, ← mul_add, polar_norm]
  ring

theorem phase_diag {x y : E} {μ : ℂ} (hμ : conj μ * μ = 1)
    (hx : x = μ • y) : entry B ε x y x y = 0 := by
  subst x
  have hμ' : μ * conj μ = 1 := by rw [mul_comm, hμ]
  simp [entry, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hμ, hμ']

theorem phase_cross (h : Pure B ε) {x y z w : E} {μ : ℂ}
    (hx : x = μ • y) (hg : ⟪x,z⟫_ℂ = ⟪y,w⟫_ℂ) :
    0 ≤ entry B ε x y z w + entry B ε z w x y := by
  subst x
  have ho : ⟪y, conj μ • z - w⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, ← inner_smul_left, hg, sub_self]
  have hc := cross_nonneg B ε h ho
  unfold entry
  rw [← Finset.sum_add_distrib]
  refine le_trans hc (le_of_eq (Finset.sum_congr rfl ?_))
  intro a _
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, starRingEnd_self_apply, mul_add]

/-- Drop one column on which the two maps agree up to a phase.
This works just as well when both images of the column vanish. -/
theorem remove_phase {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∈ s) (h : Pure B ε) {v w : ι → E} (hg : commonGram v w)
    {μ : ℂ} (hμ : conj μ * μ = 1) (hx : v i = μ • w i) :
    gap B ε (s.erase i) v w ≤ gap B ε s v w := by
  let f := fun j k => entry B ε (v j) (w j) (v k) (w k)
  have hdiag : f i i = 0 := phase_diag B ε hμ hx
  have hh : 0 ≤ ∑ j ∈ s.erase i, (f i j + f j i) := by
    exact Finset.sum_nonneg fun j _ => phase_cross B ε h hx (hg i j)
  rw [Finset.sum_add_distrib] at hh
  change (∑ j ∈ s.erase i, ∑ k ∈ s.erase i, f j k) ≤ ∑ j ∈ s, ∑ k ∈ s, f j k
  have hrow : ∀ j, ∑ k ∈ s, f j k = (∑ k ∈ s.erase i, f j k) + f j i :=
    fun j => (Finset.sum_erase_add s (f j) hi).symm
  rw [← Finset.sum_erase_add s (fun j => ∑ k ∈ s, f j k) hi, hrow i,
    hdiag, add_zero]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib]
  linarith

end PolarTest
