import RankTest.Auxiliary
import RankTest.Lower
import RankTest.Phase

/-!
Finite ensembles of joint vectors. Squared lengths already contain
the probabilities. Both marginals are equalities of operators.
Taking the infimum of all trial costs then gives the centred cost.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {A : Type*} (C : A → G →ₗ[ℂ] G) [Fintype A] (ε : A → ℝ)

variable [FiniteDimensional ℂ G]
variable {ι : Type} [Fintype ι]

def Joins (X : ι → G →ₗ[ℂ] G) (R S : G →ₗ[ℂ] G) : Prop :=
  (∑ i, first (X i)) = R ∧ (∑ i, second (X i)) = S

def total (X : ι → G →ₗ[ℂ] G) := ∑ i, energy C ε (X i)

def trials (R S : G →ₗ[ℂ] G) : Set ℝ :=
  {r | ∃ (κ : Type) (_ : Fintype κ) (X : κ → G →ₗ[ℂ] G), Joins X R S ∧ total C ε X = r}

def cost (R S : G →ₗ[ℂ] G) := sInf (trials C ε R S)

def centred (R S : G →ₗ[ℂ] G) :=
  cost C ε R S - (cost C ε R R + cost C ε S S) / 2

def Mixed : Prop := ∀ R S, (trials C ε R S).Nonempty → 0 ≤ centred C ε R S

theorem trials_bdd (hc : ∀ a, (C a).IsSymmetric) (R S : G →ₗ[ℂ] G) :
    BddBelow (trials C ε R S) := by
  refine ⟨lower C ε R S,?_⟩
  rintro r ⟨κ, inst, X, hX, rfl⟩
  rw [← hX.1,← hX.2,lower_sum]
  exact Finset.sum_le_sum fun i _ => cost_lower C ε hc (X i)

theorem cost_le (hc : ∀ a, (C a).IsSymmetric) {R S : G →ₗ[ℂ] G}
    {X : ι → G →ₗ[ℂ] G} (hx : Joins X R S) : cost C ε R S ≤ total C ε X :=
  csInf_le (trials_bdd C ε hc R S) (show total C ε X ∈ trials C ε R S from
    ⟨ι, inferInstance, X, hx, rfl⟩)

theorem replace_plan (hc : ∀ a, (C a).IsSymmetric) (hp : AllTests C ε)
    {R S : G →ₗ[ℂ] G} {X : ι → G →ₗ[ℂ] G} (hx : Joins X R S) :
    ∃ P Q : ι → G →ₗ[ℂ] G, Joins P R R ∧ Joins Q S S ∧
      total C ε P + total C ε Q ≤ 2 * total C ε X := by
  choose P Q h using (fun i => replace_vector C ε hc hp (X i))
  refine ⟨P,Q,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact (Finset.sum_congr rfl (fun i _ => (h i).1)).trans hx.1
  · exact (Finset.sum_congr rfl (fun i _ => (h i).2.1)).trans hx.1
  · exact (Finset.sum_congr rfl (fun i _ => (h i).2.2.1)).trans hx.2
  · exact (Finset.sum_congr rfl (fun i _ => (h i).2.2.2.1)).trans hx.2
  · unfold total
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).2.2.2.2

theorem polar_to_mixed (hc : ∀ a, (C a).IsSymmetric) (hp : AllTests C ε) :
    Mixed C ε := by
  intro R S hn
  apply sub_nonneg.mpr
  apply le_csInf hn
  rintro r ⟨κ, inst, X, hx, rfl⟩
  obtain ⟨P,Q,hP,hQ,h⟩ := replace_plan C ε hc hp hx
  have h1 := cost_le C ε hc hP
  have h2 := cost_le C ε hc hQ
  linarith

theorem rank_to_mixed (hc : ∀ a, (C a).IsSymmetric) (hd : 2 ≤ finrank ℂ G)
    (h : AtMost C ε (finrank ℂ G - 1)) : Mixed C ε :=
  polar_to_mixed C ε hc ((rank_cutoff C ε hd).mpr h)

theorem aux_to_mixed (hc : ∀ a, (C a).IsSymmetric) (s t : ℕ)
    (ht : cutoff (finrank ℂ G) s ≤ t)
    (hp : Pure (fun a => copyOp (Fin t) (C a)) ε) :
    Mixed (fun a => copyOp (Fin s) (C a)) ε :=
  polar_to_mixed _ ε (amp_symm C _ hc (copies_amplify C (Fin s)))
    (pure_to_polar C ε hc s t ht hp)

end PolarTest
