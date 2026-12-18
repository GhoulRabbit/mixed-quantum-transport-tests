import RankTest.Witness

/-!
Real signed quadratic forms on measured coefficients. NoPlane says
that two negative vectors in the measured set are never orthogonal
for the signed form. It yields one linear constraint, and therefore
one Hermitian witness on the amplified space.
-/

open scoped InnerProductSpace ComplexConjugate
open Finset
noncomputable section
namespace PolarTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : Type*} [Fintype A] (B : A → E →ₗ[ℂ] E) (ε : A → ℝ)

def quad (x : A → ℝ) : ℝ := ∑ a, ε a * (x a)^2

def NoPlane (M : (A → ℝ) → Prop) : Prop :=
  ∀ x y, M x → M y → quad ε x < 0 → quad ε y < 0 →
    (∑ a, ε a * x a * y a) ≠ 0

theorem hyperplane {M : (A → ℝ) → Prop} (h : NoPlane ε M) :
    ∃ r : A → ℝ, ∀ x, M x → (∑ a, r a * x a) = 0 → 0 ≤ quad ε x := by
  by_cases hn : ∃ y, M y ∧ quad ε y < 0
  · obtain ⟨y,hy,hny⟩ := hn
    refine ⟨fun a => ε a * y a, fun x hx ho => le_of_not_gt ?_⟩
    intro hnx
    exact h y x hy hx hny hnx ho
  · push_neg at hn
    exact ⟨0, fun x hx _ => hn x hx⟩

def contrast (x y z w : E) (a : A) : ℂ :=
  ⟪x,B a z⟫_ℂ - ⟪y,B a w⟫_ℂ

def realizes (M : (A → ℝ) → Prop) : Prop :=
  ∀ x y z w : E, ⟪x,z⟫_ℂ = ⟪y,w⟫_ℂ → M (fun a => (contrast B x y z w a).re)

omit [Fintype A] in
theorem imag_realizes {M : (A → ℝ) → Prop} (h : realizes B M) {x y z w : E}
    (hg : ⟪x,z⟫_ℂ = ⟪y,w⟫_ℂ) : M (fun a => (contrast B x y z w a).im) := by
  have ht := h x y (-Complex.I • z) (-Complex.I • w)
    (by rw [inner_smul_right, inner_smul_right, hg])
  simpa only [contrast, map_smul, inner_smul_right, Complex.sub_re,
    Complex.sub_im, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] using ht

def combination (r : A → ℝ) := ∑ a, (r a : ℂ) • B a

theorem combination_symm (r : A → ℝ) (h : ∀ a, (B a).IsSymmetric) :
    (combination B r).IsSymmetric := by
  intro x y
  simp only [combination, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun a _ => congrArg ((r a:ℂ) * ·) (h a x y)

theorem combination_eval (r : A → ℝ) (x y z w : E) :
    ⟪x,combination B r z⟫_ℂ - ⟪y,combination B r w⟫_ℂ =
      ∑ a, (r a : ℂ) * contrast B x y z w a := by
  simp only [combination, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
    inner_smul_right, contrast, mul_sub, Finset.sum_sub_distrib]

theorem split_entry (x y z w : E) :
    entry B ε x y z w = quad ε (fun a => (contrast B x y z w a).re) +
      quad ε (fun a => (contrast B x y z w a).im) := by
  unfold entry quad contrast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.sq_norm, Complex.normSq_apply, mul_add, sq, sq]

theorem witness_of_constraint (M : (A → ℝ) → Prop) (hm : realizes B M)
    (r : A → ℝ) (hr : ∀ x, M x → (∑ a, r a * x a) = 0 → 0 ≤ quad ε x) :
    Witness B ε (combination B r) := by
  intro x y z w hg he
  have h0 := sub_eq_zero.mpr he
  rw [combination_eval] at h0
  rw [split_entry]
  apply add_nonneg
  · apply hr _ (hm x y z w hg)
    simpa [Complex.re_sum, Complex.mul_re] using congrArg Complex.re h0
  · apply hr _ (imag_realizes B hm hg)
    simpa [Complex.im_sum, Complex.mul_im] using congrArg Complex.im h0

theorem suffices_no_plane [FiniteDimensional ℂ E] (hs : ∀ a, (B a).IsSymmetric)
    (hp : Pure B ε) {M : (A → ℝ) → Prop} (hm : realizes B M) (hn : NoPlane ε M) :
    AllTests B ε := by
  obtain ⟨r, hr⟩ := hyperplane ε hn
  exact kernel_suffices B ε hp (combination_symm B r hs)
    (witness_of_constraint B ε M hm r hr)

end PolarTest
