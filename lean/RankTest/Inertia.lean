import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith

/-!
An inertia count is greater than k when the form is positive on
the unit sphere of a subspace of dimension greater than k.
Openness only needs compactness of a fixed unit sphere.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def Large (k : ℕ) (X : G →ₗ[ℂ] G) : Prop :=
  ∃ S : Submodule ℂ G, k < finrank ℂ S ∧
    ∀ x : G, x ∈ S → ‖x‖ = 1 → 0 < (⟪x,X x⟫_ℂ).re

def SmallBoth (k : ℕ) (X : G →ₗ[ℂ] G) := ¬ Large k X ∧ ¬ Large k (-X)

theorem large_mono {k l : ℕ} {X : G →ₗ[ℂ] G} (hkl : k ≤ l) (h : Large l X) :
    Large k X := by
  obtain ⟨S, hS, hh⟩ := h
  exact ⟨S,lt_of_le_of_lt hkl hS,hh⟩

theorem unit_in {S : Submodule ℂ G} (hd : 0 < finrank ℂ S) :
    ∃ y : G, y ∈ S ∧ ‖y‖ = 1 := by
  haveI := Module.nontrivial_of_finrank_pos hd
  obtain ⟨x,hx⟩ := exists_ne (0 : S)
  have hx0 : (x : G) ≠ 0 := fun h => hx (Subtype.ext h)
  exact ⟨(‖(x:G)‖:ℂ)⁻¹ • (x:G), S.smul_mem _ x.property, norm_smul_inv_norm hx0⟩

variable [FiniteDimensional ℂ G]

theorem not_both_large {X : G →ₗ[ℂ] G} {k : ℕ} (hk : finrank ℂ G ≤ 2 * k + 1)
    (hp : Large k X) (hn : Large k (-X)) : False := by
  obtain ⟨S, hs, hS⟩ := hp
  obtain ⟨T, ht, hT⟩ := hn
  have hi : 0 < finrank ℂ ↥(S ⊓ T) := by
    have ht1 := Submodule.finrank_sup_add_finrank_inf_eq S T
    have ht2 := (S ⊔ T : Submodule ℂ G).finrank_le
    omega
  obtain ⟨x,hx,h1⟩ := unit_in hi
  have hp' := hS x hx.1 h1
  have hn' := hT x hx.2 h1
  rw [LinearMap.neg_apply, inner_neg_right, Complex.neg_re] at hn'
  linarith

theorem large_open (k : ℕ) (P : ℝ → G →ₗ[ℂ] G)
    (hc : Continuous fun z : ℝ × G => P z.1 z.2) :
    IsOpen {t | Large k (P t)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨S,hs,hS⟩
  haveI : ProperSpace S := FiniteDimensional.proper ℂ S
  have hu : Continuous (fun z : ℝ × S => (z.2 : G)) :=
    continuous_subtype_val.comp continuous_snd
  have hv : Continuous (fun z : ℝ × S => (⟪(z.2:G), P z.1 z.2⟫_ℂ).re) :=
    Complex.continuous_re.comp (hu.inner (hc.comp (continuous_fst.prodMk hu)))
  have hh : ∀ᶠ r in 𝓝 t, ∀ x ∈ Metric.sphere (0:S) 1, 0 < (⟪(x:G), P r x⟫_ℂ).re := by
    apply (isCompact_sphere (0:S) 1).eventually_forall_of_forall_eventually
    intro x hx
    have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    exact (isOpen_lt continuous_const hv).mem_nhds (x := (t,x)) (hS x x.property hx1)
  apply hh.mono
  intro r hr
  refine ⟨S, hs, fun x hx h1 => hr ⟨x,hx⟩ ?_⟩
  simpa [Metric.mem_sphere] using h1

theorem balanced_on_path (k : ℕ) (hk : finrank ℂ G ≤ 2*k+1)
    (P : ℝ → G →ₗ[ℂ] G) (hc : Continuous fun z : ℝ × G => P z.1 z.2)
    (hend : P 1 = -P 0) : ∃ t, SmallBoth k (P t) := by
  by_contra! h
  let U := {t | Large k (P t)}
  let V := {t | Large k (-(P t))}
  have hu : IsOpen U := large_open k P hc
  have hv : IsOpen V := large_open k (fun t => -(P t)) hc.neg
  have hor (t : ℝ) : t ∈ U ∨ t ∈ V := by
    by_contra! hn
    exact h t hn
  have hn : P 0 = -P 1 := by rw [hend, neg_neg]
  have hU : (Set.univ ∩ U).Nonempty := by
    rcases hor 0 with h0 | h0
    · exact ⟨0, Set.mem_univ _, h0⟩
    · exact ⟨1, Set.mem_univ _, show Large k (P 1) by rw [hend]; exact h0⟩
  have hV : (Set.univ ∩ V).Nonempty := by
    rcases hor 0 with h0 | h0
    · exact ⟨1, Set.mem_univ _, show Large k (-P 1) by rw [← hn]; exact h0⟩
    · exact ⟨0, Set.mem_univ _, h0⟩
  obtain ⟨t,_,h1,h2⟩ := isPreconnected_univ U V hu hv (fun t _ => hor t) hU hV
  exact not_both_large (X:=P t) hk h1 h2

omit [FiniteDimensional ℂ G] in
theorem trace_diagonal {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ G)
    (X : G →ₗ[ℂ] G) :
    LinearMap.trace ℂ G X = ∑ i, ⟪b i, X (b i)⟫_ℂ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis X]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    b.coe_toBasis_repr_apply, b.coe_toBasis, b.repr_apply_apply]

theorem no_full_positive {X : G →ₗ[ℂ] G} (h : LinearMap.trace ℂ G X = 0) :
    ¬ Large (finrank ℂ G - 1) X := by
  rintro ⟨S,hs,hS⟩
  have hl := S.finrank_le
  have hd : 0 < finrank ℂ G := by omega
  have htop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  subst S
  let b := stdOrthonormalBasis ℂ G
  haveI : Nonempty (Fin (finrank ℂ G)) := ⟨⟨0,hd⟩⟩
  have ht := congrArg Complex.re h
  rw [trace_diagonal b, Complex.re_sum, Complex.zero_re] at ht
  have hp : 0 < ∑ i, (⟪b i, X (b i)⟫_ℂ).re :=
    Finset.sum_pos (fun i _ => hS (b i) Submodule.mem_top (b.orthonormal.1 i))
      Finset.univ_nonempty
  exact (ne_of_gt hp) ht

theorem traceless_small {X : G →ₗ[ℂ] G} (h : LinearMap.trace ℂ G X = 0) :
    SmallBoth (finrank ℂ G - 1) X :=
  ⟨no_full_positive h, no_full_positive (by rw [map_neg, h, neg_zero])⟩

end PolarTest
