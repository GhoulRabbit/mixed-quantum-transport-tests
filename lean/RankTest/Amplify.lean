import RankTest.Blocks
import RankTest.Doubling

/-!
The physical system is G. A vector in E is given by S many components
in G. The two identities for an amplification are the inner product
and observable matrix element formulas in these coordinates.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {A : Type*} (C : A → G →ₗ[ℂ] G) [Fintype A] (ε : A → ℝ)

variable {S : Type*} [Fintype S]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (B : A → E →ₗ[ℂ] E)

structure Amplifies (f : E → S → G) : Prop where
  gram : ∀ x z, ⟪x,z⟫_ℂ = ∑ i, ⟪f x i,f z i⟫_ℂ
  obs : ∀ a x z, ⟪x,B a z⟫_ℂ = ∑ i, ⟪f x i,C a (f z i)⟫_ℂ

omit [Fintype A] in
theorem symm_complex {T : G →ₗ[ℂ] G} (hs : T.IsSymmetric) (x z : G) :
    ⟪z,T x⟫_ℂ = conj ⟪x,T z⟫_ℂ := by
  rw [inner_conj_symm, hs z x]

omit [Fintype A] in
theorem amp_symm (hc : ∀ a, (C a).IsSymmetric) {f : E → S → G}
    (ha : Amplifies C B f) (a : A) : (B a).IsSymmetric := by
  intro x z
  rw [← inner_conj_symm, ha.obs, ha.obs, map_sum]
  exact Finset.sum_congr rfl fun i _ => (symm_complex (hc a) _ _).symm

def measurement (x z : S → G) (a : A) : ℂ := ∑ i, ⟪x i,C a (z i)⟫_ℂ

omit [Fintype A] in
theorem measurement_flip (hc : ∀ a, (C a).IsSymmetric) (x z : S → G) (a : A) :
    measurement C z x a = conj (measurement C x z a) := by
  unfold measurement
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => symm_complex (hc a) _ _

omit [Fintype A] in
theorem measurement_real (hc : ∀ a, (C a).IsSymmetric) (x : S → G) (a : A) :
    (measurement C x x a).im = 0 := by
  have h := congrArg Complex.im (measurement_flip C hc x x a)
  rw [Complex.conj_im] at h
  linarith

variable [FiniteDimensional ℂ G]

theorem pure_lists (hc : ∀ a, (C a).IsSymmetric) (ht : Level C ε (Fintype.card S))
    {x y : S → G} (hxy : (∑ i, ⟪x i,x i⟫_ℂ) = ∑ i, ⟪y i,y i⟫_ℂ) :
    0 ≤ ∑ a, ε a * ‖measurement C x x a - measurement C y y a‖^2 := by
  have h0 : feasible (block x x - block y y) :=
    ⟨(diagonal_block x).sub (diagonal_block y),
      by rw [map_sub, block_trace, block_trace, hxy, sub_self]⟩
  have hq := ht _ h0 (paired_small x y)
  refine le_trans hq (le_of_eq (Finset.sum_congr rfl ?_))
  intro a _
  have h1 : measure C (block x x - block y y) a =
      (measurement C x x a - measurement C y y a).re := by
    simp only [measure, mul_sub, map_sub, block_expect, measurement]
  rw [h1, Complex.sq_norm, Complex.normSq_apply, sq, Complex.sub_im,
    measurement_real C hc, measurement_real C hc, sub_self, mul_zero, add_zero]

theorem amp_pure (hc : ∀ a, (C a).IsSymmetric) {f : E → S → G}
    (ha : Amplifies C B f) (ht : Level C ε (Fintype.card S)) : Pure B ε := by
  intro x y h
  rw [ha.gram, ha.gram] at h
  have hp := pure_lists C ε hc ht h
  simpa only [entry, ha.obs, measurement] using hp

theorem amp_double (hc : ∀ a, (C a).IsSymmetric) {f : E → S → G}
    (ha : Amplifies C B f) (ht : Level C ε (2 * Fintype.card S)) : TwoCopy B ε := by
  intro x y z w h
  let u := Sum.elim (f x) (f y)
  let v := Sum.elim (f z) (f w)
  have hg : (∑ i, ⟪u i,u i⟫_ℂ) = ∑ i, ⟪v i,v i⟫_ℂ := by
    simp only [u,v,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    simpa only [ha.gram] using h
  have ht' : Level C ε (Fintype.card (S ⊕ S)) := by
    rw [Fintype.card_sum, ← two_mul]
    exact ht
  have hp := pure_lists C ε hc ht' hg
  simpa only [measurement, u, v, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    ha.obs] using hp

end PolarTest
