import RankTest.Frames

/-!
The reduction needs a single column agreeing up to phase after a unitary
change of coordinates. The next module supplies it, including in the
singular case. Here the column space may have arbitrary finite dimension.
-/

open scoped InnerProductSpace ComplexConjugate
open Finset
noncomputable section
namespace PolarTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : Type*} [Fintype A] (B : A → E →ₗ[ℂ] E) (ε : A → ℝ)

def AtMost (k : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ k →
    ∀ v w : ι → E, commonGram v w → 0 ≤ gap B ε univ v w

def AllTests : Prop :=
  ∀ (ι : Type) [Fintype ι], ∀ v w : ι → E,
    commonGram v w → 0 ≤ gap B ε univ v w

theorem as_subtype {ι : Type*} (s : Finset ι) (v w : ι → E) :
    gap B ε s v w = gap B ε univ (v ∘ ((↑) : s → ι)) (w ∘ ((↑) : s → ι)) := by
  unfold gap
  rw [← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_attach s]
  rfl

theorem tests_of_atMost {k : ℕ} (h : AtMost B ε k) (ι : Type) :
    Tests B ε ι k := by
  intro s hs v w hg
  rw [as_subtype]
  exact h s (by simpa using hs) _ _ fun i j => hg i j

theorem atMost_of_all (h : AllTests B ε) (k : ℕ) : AtMost B ε k :=
  fun ι _ _ => h ι

variable [FiniteDimensional ℂ E]

/-- The only column selection property used in the reduction. -/
def PhaseChoice (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : Prop :=
  ∀ (ι : Type) [Fintype ι], Module.finrank ℂ E ≤ Fintype.card ι →
    ∀ V W : EuclideanSpace ℂ ι →ₗ[ℂ] E, GramMaps V W →
    ∃ x : EuclideanSpace ℂ ι, x ≠ 0 ∧ ∃ μ : ℂ, conj μ * μ = 1 ∧ V x = μ • W x

theorem shorten (hd : 2 ≤ Module.finrank ℂ E) (hp : Pure B ε) (hphase : PhaseChoice E)
    {ι : Type} [Fintype ι] (hn : Module.finrank ℂ E ≤ Fintype.card ι)
    {v w : ι → E} (hg : commonGram v w) :
    ∃ (κ : Type) (_ : Fintype κ) (v' w' : κ → E), Fintype.card κ + 1 = Fintype.card ι ∧
      commonGram v' w' ∧ gap B ε univ v' w' ≤ gap B ε univ v w := by
  classical
  let b := EuclideanSpace.basisFun ι ℂ
  obtain ⟨V,W,hv,hw,hg'⟩ := columns_as_maps b hg
  obtain ⟨x,hx,μ,hμ,hxμ⟩ := hphase ι hn V W hg'
  have hcard : 0 < Fintype.card ι := lt_of_lt_of_le (by omega) hn
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hcard
  obtain ⟨c, hc⟩ := choose_column i (show Module.finrank ℂ (EuclideanSpace ℂ ι) =
    Fintype.card ι by simp) hx
  have hci : (V ∘ c) i = μ • (W ∘ c) i := by
    simp only [Function.comp_apply, hc, map_smul, hxμ]
    rw [smul_comm]
  have hcg : commonGram (V ∘ c) (W ∘ c) := fun j k => hg' (c j) (c k)
  have cut := remove_phase B ε (Finset.mem_univ i) hp hcg hμ hci
  rw [as_subtype B ε (univ.erase i), ← gap_basis B ε V W b c, hv, hw] at cut
  let s := (Finset.univ : Finset ι).erase i
  refine ⟨s, inferInstance, (V ∘ c) ∘ ((↑) : s → ι), (W ∘ c) ∘ ((↑) : s → ι),
    ?_, fun j k => hcg j k, cut⟩
  rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  omega

theorem reduce (hd : 2 ≤ Module.finrank ℂ E) (hphase : PhaseChoice E)
    (h : AtMost B ε (Module.finrank ℂ E - 1)) : AllTests B ε := by
  have hp := pure_of_tests B ε () (by omega) (tests_of_atMost B ε h Unit)
  suffices aux : ∀ n : ℕ, ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ n →
      ∀ v w : ι → E, commonGram v w → 0 ≤ gap B ε univ v w from
    fun ι _ => aux (Fintype.card ι) ι le_rfl
  intro n
  induction n with
  | zero =>
    intro ι _ hn
    exact h ι (by omega)
  | succ n ih =>
    intro ι _ hn v w hg
    by_cases hs : Fintype.card ι ≤ Module.finrank ℂ E - 1
    · exact h ι hs v w hg
    obtain ⟨κ, inst, v', w', hκ, hg', hle⟩ := shorten B ε hd hp hphase (by omega) hg
    exact le_trans (ih κ (by omega) v' w' hg') hle

end PolarTest
