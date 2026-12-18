import RankTest.Amplify

/-!
Auxiliary dimension cutoff at the polar stage. If the ambient dimension
is d and the auxiliary dimension s, an inertia test at level
max (min s (d-1)) (min (2*s) (d/2)) controls every common-Gram array.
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

def mirror (x z : S → G) := (((1/2:ℝ):ℂ)) • (block x z + block z x)

theorem mirror_symm (x z : S → G) : (mirror x z).IsSymmetric := by
  apply LinearMap.IsSymmetric.smul (Complex.conj_ofReal _)
  intro u v
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right, block_flip]
  exact add_comm _ _

variable [FiniteDimensional ℂ G]

theorem mirror_trace (x z : S → G) :
    LinearMap.trace ℂ G (mirror x z) =
    ((1/2:ℝ):ℂ) * ((∑ i, ⟪x i,z i⟫_ℂ) + conj (∑ i, ⟪x i,z i⟫_ℂ)) := by
  simp only [mirror, map_smul, map_add, block_trace, smul_eq_mul, map_sum, inner_conj_symm]

omit [Fintype A] in
theorem mirror_measures (hc : ∀ a, (C a).IsSymmetric) (x z : S → G) (a : A) :
    measure C (mirror x z) a = (measurement C x z a).re := by
  unfold measure mirror
  rw [mul_smul_comm, mul_add, map_smul, map_add, block_expect, block_expect, smul_eq_mul]
  change (((1/2:ℝ):ℂ) * (measurement C x z a + measurement C z x a)).re = _
  rw [measurement_flip C hc x z a, Complex.mul_re, Complex.add_re, Complex.conj_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

omit [Fintype A] in
theorem amp_realizes (hc : ∀ a, (C a).IsSymmetric) {f : E → S → G}
    (ha : Amplifies C B f) : realizes B (observed C) := by
  intro x y z w hg
  refine ⟨mirror (f x) (f z) - mirror (f y) (f w),
    ⟨(mirror_symm _ _).sub (mirror_symm _ _), ?_⟩, ?_⟩
  · rw [map_sub, mirror_trace, mirror_trace, ← ha.gram, ← ha.gram, hg, sub_self]
  · funext a
    have hn (X Y : G →ₗ[ℂ] G) :
        measure C (X - Y) a = measure C X a - measure C Y a := by
      simp only [measure, mul_sub, map_sub, Complex.sub_re]
    rw [hn, mirror_measures C hc, mirror_measures C hc]
    simp only [contrast, ha.obs, measurement, Complex.sub_re]

def cutoff (d s : ℕ) := max (min s (d-1)) (min (2*s) (d/2))

theorem aux_suffices [FiniteDimensional ℂ E] (hc : ∀ a, (C a).IsSymmetric)
    {f : E → S → G} (ha : Amplifies C B f) {t : ℕ}
    (ht : cutoff (finrank ℂ G) (Fintype.card S) ≤ t)
    (hp : Level C ε t) : AllTests B ε := by
  obtain ⟨hs,hd⟩ := max_le_iff.mp ht
  rcases min_le_iff.mp hd with h2 | hhalf
  · have h2p := amp_double C ε B hc ha (level_mono C ε h2 hp)
    intro ι _ v w hg
    exact two_copy_suffices B ε h2p hg _
  · have h1p := amp_pure C ε B hc ha (level_clamp C ε hp hs)
    exact suffices_no_plane B ε (amp_symm C B hc ha) h1p
      (amp_realizes C B hc ha) (level_half C ε hp hhalf)

/-- The standard component model actually has the required identities. -/
def copyOp (S : Type*) [Fintype S] (T : G →ₗ[ℂ] G) :
    (PiLp 2 (fun _ : S => G)) →ₗ[ℂ] (PiLp 2 (fun _ : S => G)) where
  toFun x := (WithLp.equiv _ _).symm (fun i => T (x i))
  map_add' x y := by ext i; exact map_add T (x i) (y i)
  map_smul' c x := by ext i; exact map_smul T c (x i)

omit [FiniteDimensional ℂ G] [Fintype A] in
theorem copies_amplify (S : Type*) [Fintype S] :
    Amplifies C (fun a => copyOp S (C a)) (fun x i => x i) := by
  constructor
  · intro x z
    exact PiLp.inner_apply x z
  · intro a x z
    exact PiLp.inner_apply x (copyOp S (C a) z)

theorem standard_aux (hc : ∀ a, (C a).IsSymmetric) (s t : ℕ)
    (ht : cutoff (finrank ℂ G) s ≤ t) (hp : Level C ε t) :
    AllTests (fun a => copyOp (Fin s) (C a)) ε := by
  apply aux_suffices C ε _ hc (copies_amplify C (Fin s)) _ hp
  simpa using ht

end PolarTest
