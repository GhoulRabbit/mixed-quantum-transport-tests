import RankTest.Decompose

/-!
The implication in the polar formulation of Theorem 1 starts from
the diagonal one-column inequalities themselves. In particular the
inertia formulation used internally entails no extra hypothesis.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {A : Type*} (C : A → G →ₗ[ℂ] G) [Fintype A] (ε : A → ℝ)

variable [FiniteDimensional ℂ G]

theorem pure_iff_level (hc : ∀ a, (C a).IsSymmetric) (k : ℕ) :
    Pure (fun a => copyOp (Fin k) (C a)) ε ↔ Level C ε k := by
  have ha := copies_amplify C (Fin k)
  constructor
  · intro h X hx hk
    obtain ⟨x,y,rfl⟩ := spectral_split hx.1 hk
    let u : PiLp 2 (fun _ : Fin k => G) := (WithLp.equiv _ _).symm x
    let v : PiLp 2 (fun _ : Fin k => G) := (WithLp.equiv _ _).symm y
    have ht := hx.2
    rw [map_sub, block_trace, block_trace, sub_eq_zero] at ht
    have he : ⟪u,u⟫_ℂ = ⟪v,v⟫_ℂ := by
      rw [ha.gram, ha.gram]
      exact ht
    refine le_trans (h u v he) (le_of_eq (Finset.sum_congr rfl ?_))
    intro a _
    have h1 : ⟪u,copyOp (Fin k) (C a) u⟫_ℂ = measurement C x x a := ha.obs a u u
    have h2 : ⟪v,copyOp (Fin k) (C a) v⟫_ℂ = measurement C y y a := ha.obs a v v
    have h3 : measure C (block x x - block y y) a =
        (measurement C x x a - measurement C y y a).re := by
      simp only [measure,mul_sub,map_sub,block_expect,measurement]
    rw [h1, h2, h3, Complex.sq_norm, Complex.normSq_apply, sq, Complex.sub_im,
      measurement_real C hc, measurement_real C hc, sub_self,mul_zero,add_zero]
  · intro h
    exact amp_pure C ε _ hc ha (by simpa)

theorem pure_to_polar (hc : ∀ a, (C a).IsSymmetric) (s t : ℕ)
    (ht : cutoff (finrank ℂ G) s ≤ t)
    (hp : Pure (fun a => copyOp (Fin t) (C a)) ε) :
    AllTests (fun a => copyOp (Fin s) (C a)) ε :=
  standard_aux C ε hc s t ht ((pure_iff_level C ε hc t).mp hp)

/-- Negative polar arrays imply a negative equal-length vector pair
at the indicated auxiliary dimension. -/
theorem pure_counterexample (hc : ∀ a, (C a).IsSymmetric) (s t : ℕ)
    (ht : cutoff (finrank ℂ G) s ≤ t) {ι : Type} [Fintype ι]
    {v w : ι → PiLp 2 (fun _ : Fin s => G)} (hg : commonGram v w)
    (hn : gap (fun a => copyOp (Fin s) (C a)) ε univ v w < 0) :
    ∃ x y, ⟪x,x⟫_ℂ = ⟪y,y⟫_ℂ ∧
      entry (fun a => copyOp (Fin t) (C a)) ε x y x y < 0 := by
  by_contra! h
  exact not_lt_of_ge (pure_to_polar C ε hc s t ht h ι v w hg) hn

end PolarTest
