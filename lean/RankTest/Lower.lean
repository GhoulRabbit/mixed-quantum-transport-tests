import RankTest.Energy

/-!
A uniform lower bound on a signed cost for plans with prescribed
marginals. Consequently the real infima below require no hypothesis of
attainment or a positive sign for any given coefficient.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {A : Type*} (C : A → G →ₗ[ℂ] G) [Fintype A] (ε : A → ℝ)

variable [FiniteDimensional ℂ G]

def squareHS (X : G →ₗ[ℂ] G) := (LinearMap.trace ℂ G (second X)).re

theorem squareHS_nonneg (X : G →ₗ[ℂ] G) : 0 ≤ squareHS X := by
  unfold squareHS
  rw [trace_diagonal (stdOrthonormalBasis ℂ G),Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  let b := stdOrthonormalBasis ℂ G
  change 0 ≤ (⟪b i,LinearMap.adjoint X (X (b i))⟫_ℂ).re
  rw [LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast
  simp [sq,Complex.mul_re]
  exact mul_self_nonneg _

theorem adjoint_times (X Y : G →ₗ[ℂ] G) :
    LinearMap.adjoint (X * Y) = LinearMap.adjoint Y * LinearMap.adjoint X :=
  LinearMap.adjoint_comp X Y

theorem squares {T : G →ₗ[ℂ] G} (ht : T.IsSymmetric) (X : G →ₗ[ℂ] G) :
    squareHS (T * X - X * T) = observable T X ∧
    squareHS (T * X + X * T) =
      2 * (bodyCost T (first X) + bodyCost T (second X)) - observable T X := by
  have ha : LinearMap.adjoint T = T := ((LinearMap.eq_adjoint_iff T T).mpr ht).symm
  have h1 : (LinearMap.trace ℂ G (LinearMap.adjoint (T * X) * (T * X))).re =
      bodyCost T (first X) := by
    rw [adjoint_times,ha,mul_assoc,LinearMap.trace_mul_comm]
    simp only [bodyCost,first,mul_assoc]
  have h2 : (LinearMap.trace ℂ G (LinearMap.adjoint (X * T) * (X * T))).re =
      bodyCost T (second X) := by
    rw [adjoint_times,ha,← mul_assoc,LinearMap.trace_mul_comm]
    simp only [bodyCost,second,mul_assoc]
  have h3 : (LinearMap.trace ℂ G (LinearMap.adjoint (T * X) * (X * T))).re =
      interaction T X := by
    rw [adjoint_times,ha,← mul_assoc,LinearMap.trace_mul_comm]
    simp only [interaction,mul_assoc]
  have h4 : (LinearMap.trace ℂ G (LinearMap.adjoint (X * T) * (T * X))).re =
      interaction T X := by rw [adjoint_times,ha,interaction]
  simp only [squareHS,second,map_sub,map_add,mul_sub,sub_mul,mul_add,add_mul,
    Complex.sub_re,Complex.add_re,h1,h2,h3,h4]
  unfold observable second
  constructor <;> ring

theorem body_bounds {T : G →ₗ[ℂ] G} (ht : T.IsSymmetric) (X : G →ₗ[ℂ] G) (r : ℝ) :
    min r 0 * (2 * (bodyCost T (first X) + bodyCost T (second X))) ≤
      r * observable T X := by
  obtain ⟨h1,h2⟩ := squares ht X
  rcases le_total r 0 with hr|hr
  · rw [min_eq_left hr]
    apply mul_le_mul_of_nonpos_left _ hr
    exact sub_nonneg.mp (h2 ▸ squareHS_nonneg (T * X + X * T))
  · rw [min_eq_right hr, zero_mul, ← h1]
    exact mul_nonneg hr (squareHS_nonneg _)

def lower (R S : G →ₗ[ℂ] G) :=
  ∑ a, min (ε a) 0 * (2 * (bodyCost (C a) R + bodyCost (C a) S))

theorem cost_lower (hc : ∀ a, (C a).IsSymmetric) (X : G →ₗ[ℂ] G) :
    lower C ε (first X) (second X) ≤ energy C ε X :=
  Finset.sum_le_sum fun a _ => body_bounds (hc a) X (ε a)

variable {ι : Type*} [Fintype ι]
omit [FiniteDimensional ℂ G] in
theorem body_sum (T : G →ₗ[ℂ] G) (x : ι → G →ₗ[ℂ] G) :
    bodyCost T (∑ i, x i) = ∑ i, bodyCost T (x i) := by
  simp only [bodyCost,Finset.mul_sum,map_sum,Complex.re_sum]

omit [FiniteDimensional ℂ G] in
theorem lower_sum (x y : ι → G →ₗ[ℂ] G) :
    lower C ε (∑ i, x i) (∑ i, y i) = ∑ i, lower C ε (x i) (y i) := by
  unfold lower
  simp only [body_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

end PolarTest
