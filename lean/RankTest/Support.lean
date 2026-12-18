import RankTest.Plans

/-!
Plans with rank-one marginals. Each joint vector is proportional to
the same rank-one operator. The proof uses only nonnegativity of the
summands in the marginal quadratic form, including for zero summands.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {ι : Type*} [Fintype ι]

theorem normed_inner {x : G} (h : ‖x‖ = 1) : ⟪x,x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,h]
  simp

theorem normed_diff {x : G} (h : ‖x‖ = 1) (u : G) :
    ⟪x, u - ⟪x,u⟫_ℂ • x⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_smul_right, normed_inner h, mul_one, sub_self]

variable [FiniteDimensional ℂ G]

theorem second_adjoint (X : G →ₗ[ℂ] G) :
    second (LinearMap.adjoint X) = first X := by
  rw [second,LinearMap.adjoint_adjoint,first]

theorem marginal_norm (X : ι → G →ₗ[ℂ] G) (u : G) :
    (∑ i, ‖X i u‖^2) = (⟪u,(∑ i,second (X i)) u⟫_ℂ).re := by
  rw [LinearMap.sum_apply,inner_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖X i u‖ ^ 2 = (⟪u,LinearMap.adjoint (X i) (X i u)⟫_ℂ).re
  rw [LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  simp [sq,Complex.mul_re]

theorem marginal_vanish {X : ι → G →ₗ[ℂ] G} {y u : G}
    (h : (∑ i,second (X i)) = outer y y) (ho : ⟪y,u⟫_ℂ = 0) (i : ι) : X i u = 0 := by
  have hall := marginal_norm X u
  rw [h,outer_apply,ho,zero_smul,inner_zero_right,Complex.zero_re] at hall
  have hle : ‖X i u‖ ^ 2 ≤ 0 := by
    rw [← hall]
    exact Finset.single_le_sum (f := fun j => ‖X j u‖^2) (fun j _ => sq_nonneg _)
      (mem_univ i)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (X i u)])

theorem range_pure {X : ι → G →ₗ[ℂ] G} {x : G} (hx : ‖x‖ = 1)
    (h : (∑ i, first (X i)) = outer x x) (i : ι) (u : G) :
    X i u = ⟪x,X i u⟫_ℂ • x := by
  let z := X i u - ⟪x,X i u⟫_ℂ • x
  have ho : ⟪x,z⟫_ℂ = 0 := normed_diff hx _
  have hh : (∑ j, second (LinearMap.adjoint (X j))) = outer x x := by
    simp_rw [second_adjoint,h]
  have hz : LinearMap.adjoint (X i) z = 0 :=
    marginal_vanish (X:=fun j => LinearMap.adjoint (X j)) hh ho i
  have ht : ⟪X i u,z⟫_ℂ = 0 := by
    rw [← LinearMap.adjoint_inner_right,hz,inner_zero_right]
  have hs : ⟪z,z⟫_ℂ = 0 := by
    change ⟪X i u - ⟪x,X i u⟫_ℂ • x,z⟫_ℂ = 0
    rw [inner_sub_left,ht,inner_smul_left,ho,mul_zero,sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hs)

theorem product_direction {X : ι → G →ₗ[ℂ] G} {x y : G} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (h1 : (∑ i,first (X i)) = outer x x)
    (h2 : (∑ i,second (X i)) = outer y y) (i : ι) :
    X i = ⟪x,X i y⟫_ℂ • outer y x := by
  ext u
  have hu := marginal_vanish h2 (normed_diff hy u) i
  rw [map_sub,map_smul,sub_eq_zero] at hu
  rw [hu,LinearMap.smul_apply,outer_apply,smul_comm]
  exact congrArg (⟪y,u⟫_ℂ • ·) (range_pure hx h1 i y)

theorem pure_weights {X : ι → G →ₗ[ℂ] G} {x y : G} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (h1 : (∑ i,first (X i)) = outer x x)
    (h2 : (∑ i,second (X i)) = outer y y) :
    (∑ i, ‖⟪x,X i y⟫_ℂ‖^2) = 1 := by
  have h := marginal_norm X y
  rw [h2,outer_apply,normed_inner hy,one_smul,normed_inner hy,Complex.one_re] at h
  refine Eq.trans (Finset.sum_congr (s₁ := univ) rfl ?_) h
  intro i _
  conv_rhs => rw [range_pure hx h1 i y,norm_smul,hx,mul_one]

theorem outer_marginals {x y : G} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    first (outer y x) = outer x x ∧ second (outer y x) = outer y y := by
  have h : LinearMap.adjoint (outer y x) = outer x y := by
    symm
    exact (LinearMap.eq_adjoint_iff _ _).mpr (outer_flip _ _)
  simp only [first, second, h, outer_product, normed_inner hx, normed_inner hy,one_smul]
  exact ⟨trivial,trivial⟩

end PolarTest
