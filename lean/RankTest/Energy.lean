import RankTest.Products
import RankTest.Factor

/-!
For each joint vector recover two self-couplings. The difference between
its doubled cost and their combined cost is twice the signed polar gap.
In the upper-bound argument an explicit choice of self-couplings
suffices, even if their individual optimality is not known.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {A : Type*} (C : A → G →ₗ[ℂ] G) [Fintype A] (ε : A → ℝ)

variable [FiniteDimensional ℂ G]
variable {ι : Type*} [Fintype ι]

def bodyCost (T Y : G →ₗ[ℂ] G) := (LinearMap.trace ℂ G (T * T * Y)).re

def observable (T X : G →ₗ[ℂ] G) :=
  bodyCost T (first X) + bodyCost T (second X) - 2 * interaction T X

def energy (X : G →ₗ[ℂ] G) := ∑ a, ε a * observable (C a) X

/-- The three terms above coincide with the energy operator in Section 2. -/
theorem commutator_cost (T X : G →ₗ[ℂ] G) :
    observable T X = (LinearMap.trace ℂ G (LinearMap.adjoint X *
      (T*T*X + X*(T*T) - (2:ℂ) • (T*X*T)))).re := by
  let Y := LinearMap.adjoint X
  have h1 : LinearMap.trace ℂ G (Y * (T*T*X)) =
      LinearMap.trace ℂ G (T*T*(X*Y)) := by
    rw [LinearMap.trace_mul_comm, mul_assoc]
  have h2 : LinearMap.trace ℂ G (Y * (X * (T*T))) =
      LinearMap.trace ℂ G (T*T*(Y*X)) := by
    rw [← mul_assoc, LinearMap.trace_mul_comm]
  have h3 : LinearMap.trace ℂ G (Y * (T*X*T)) =
      LinearMap.trace ℂ G ((T * Y) * (T * X)) := by
    rw [← mul_assoc, LinearMap.trace_mul_comm ℂ (Y * (T * X)) T, ← mul_assoc]
  change _ = (LinearMap.trace ℂ G (Y * _)).re
  rw [mul_sub, mul_add, mul_smul_comm, map_sub, map_add, map_smul, h1, h2, h3]
  simp [observable,bodyCost,first,second,interaction,Y,smul_eq_mul,Complex.mul_re]

theorem observable_gap {v w : ι → G} (hg : commonGram v w)
    {T : G →ₗ[ℂ] G} (ht : T.IsSymmetric) :
    2 * observable T (block w v) -
      (observable T (block v v) + observable T (block w w)) =
    2 * (∑ i, ∑ j, ‖⟪v i,T (v j)⟫_ℂ - ⟪w i,T (w j)⟫_ℂ‖^2) := by
  unfold observable
  rw [first_self hg, second_self hg, second_block v v, second_block w w,
    ← interaction_square ht]
  ring

theorem energy_gap (hc : ∀ a, (C a).IsSymmetric)
    {v w : ι → G} (hg : commonGram v w) :
    2 * energy C ε (block w v) -
      (energy C ε (block v v) + energy C ε (block w w)) = 2 * gap C ε univ v w := by
  rw [expand_gap]
  unfold energy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, ← mul_add, ← mul_sub, observable_gap hg (hc a), mul_left_comm]

def Replaces (X P Q : G →ₗ[ℂ] G) : Prop :=
  first P = first X ∧ second P = first X ∧ first Q = second X ∧ second Q = second X ∧
    energy C ε P + energy C ε Q ≤ 2 * energy C ε X

theorem replace_vector (hc : ∀ a, (C a).IsSymmetric)
    (ht : AllTests C ε) (X : G →ₗ[ℂ] G) :
    ∃ P Q, Replaces C ε X P Q := by
  obtain ⟨v,w,hg,rfl⟩ := factor_operator X
  refine ⟨block v v, block w w, (first_self hg).symm, ?_,
    (second_self hg).symm, ?_, ?_⟩
  · rw [second_block, first_self hg]
  · rw [second_block, second_self hg]
  · apply sub_nonneg.mp
    rw [energy_gap C ε hc hg]
    exact mul_nonneg (by norm_num) (ht _ _ _ hg)

end PolarTest
