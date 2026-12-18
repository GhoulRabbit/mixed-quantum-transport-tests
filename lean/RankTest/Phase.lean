import RankTest.Reduction
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
The upper rank cutoff of Section 6 for the signed polar test.
Two maps out of a space at least as large as the target have an
agreeing direction up to a phase if their Gram matrices coincide.
The extra columns can therefore be removed one at a time.
-/

open scoped InnerProductSpace ComplexConjugate
open Finset
noncomputable section
namespace PolarTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : Type*} [Fintype A] (B : A → E →ₗ[ℂ] E) (ε : A → ℝ)

variable [FiniteDimensional ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [Nontrivial F]

theorem agree_up_to_phase (hsize : Module.finrank ℂ E ≤ Module.finrank ℂ F)
    {V W : F →ₗ[ℂ] E} (hg : GramMaps V W) :
    ∃ x : F, x ≠ 0 ∧ ∃ μ : ℂ, conj μ * μ = 1 ∧ V x = μ • W x := by
  by_cases hinj : Function.Injective W
  · have heq : Module.finrank ℂ F = Module.finrank ℂ E :=
      le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) hsize
    have honto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj
    let U := LinearEquiv.ofBijective W ⟨hinj, honto⟩
    let T : Module.End ℂ F := U.symm.toLinearMap ∘ₗ V
    obtain ⟨μ, hμ⟩ := T.exists_eigenvalue
    obtain ⟨x,hx⟩ := hμ.exists_hasEigenvector
    have hx0 : x ≠ 0 := hx.2
    have hmul : V x = μ • W x := by
      have hk : U.symm (V x) = μ • x := hx.apply_eq_smul
      calc
        V x = U (U.symm (V x)) := (U.apply_symm_apply _).symm
        _ = μ • U x := by rw [hk, map_smul]
        _ = μ • W x := rfl
    have hy : W x ≠ 0 := fun h => hx0 (hinj (h.trans (map_zero W).symm))
    refine ⟨x,hx0,μ,?_,hmul⟩
    apply mul_right_cancel₀ (inner_self_ne_zero (𝕜 := ℂ) |>.mpr hy)
    rw [one_mul, mul_assoc, ← inner_smul_right, ← inner_smul_left, ← hmul, hg x x]
  · have hex : ∃ x, W x = 0 ∧ x ≠ 0 := by
      by_contra! h
      exact hinj ((injective_iff_map_eq_zero W).mpr h)
    obtain ⟨x,hx,hx0⟩ := hex
    have hv : V x = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp (by rw [hg x x, hx, inner_zero_left])
    exact ⟨x,hx0,1,by simp,by rw [hv, hx, smul_zero]⟩

theorem phase_exists (hd : 2 ≤ Module.finrank ℂ E) : PhaseChoice E := by
  intro ι inst hn V W hg
  have hdim : Module.finrank ℂ E ≤ Module.finrank ℂ (EuclideanSpace ℂ ι) := by
    simpa using hn
  haveI : Nontrivial (EuclideanSpace ℂ ι) :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by omega) hdim)
  exact agree_up_to_phase hdim hg

/-- Nonnegativity of the signed polar gap for any number of columns is
equivalent to testing at most d - 1 columns, where d is the physical
complex dimension. The assertion covers arbitrary real weights. -/
theorem rank_cutoff (hd : 2 ≤ Module.finrank ℂ E) :
    AllTests B ε ↔ AtMost B ε (Module.finrank ℂ E - 1) :=
  ⟨fun h => atMost_of_all B ε h _, reduce B ε hd (phase_exists hd)⟩

theorem negative_witness (hd : 2 ≤ Module.finrank ℂ E) {ι : Type} [Fintype ι]
    {v w : ι → E} (hg : commonGram v w) (hn : gap B ε univ v w < 0) :
    ∃ (κ : Type) (_ : Fintype κ), Fintype.card κ ≤ Module.finrank ℂ E - 1 ∧
      ∃ v' w' : κ → E, commonGram v' w' ∧ gap B ε univ v' w' < 0 := by
  by_contra! h
  have hall : AllTests B ε := (rank_cutoff B ε hd).mpr h
  exact (not_lt_of_ge (hall ι v w hg)) hn

end PolarTest
