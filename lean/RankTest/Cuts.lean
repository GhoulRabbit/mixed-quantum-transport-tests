import RankTest.PureCost

/-!
Every real symmetric matrix with zero diagonal is a signed sum of
squared differences. We give the three cuts for each ordered pair
and realize them on the given orthonormal basis.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {I : Type*} [Fintype I] [DecidableEq I]

def mark (i x : I) : ℝ := if x = i then 1 else 0

def cutValue (p : I × I × Fin 3) (x : I) :=
  if p.2.2 = 0 then mark p.1 x else
  if p.2.2 = 1 then mark p.2.1 x else mark p.1 x + mark p.2.1 x

def cutWeight (D : I → I → ℝ) (p : I × I × Fin 3) :=
  (if p.2.2 = 2 then -D p.1 p.2.1 else D p.1 p.2.1) / 4

theorem cut_identity (D : I → I → ℝ) (hs : ∀ i j, D i j = D j i)
    (hz : ∀ i, D i i = 0) (x y : I) :
    ∑ p, cutWeight D p * (cutValue p x - cutValue p y)^2 = D x y := by
  have one (i j : I) :
      ∑ k, cutWeight D (i,j,k) * (cutValue (i,j,k) x - cutValue (i,j,k) y)^2 =
      (-1/2:ℝ) * (mark i x - mark i y) * (D i j * (mark j x - mark j y)) := by
    rw [Fin.sum_univ_three]
    have h₀ : (0:Fin 3) ≠ 2 := by decide
    have h₁ : (1:Fin 3) ≠ 2 := by decide
    norm_num [cutWeight,cutValue,h₀,h₁,h₀.symm,h₁.symm]
    ring
  have sum_mark (f : I → ℝ) : ∑ i, f i * (mark i x - mark i y) = f x - f y := by
    simp [mark,mul_sub,Finset.sum_sub_distrib]
  simp only [Fintype.sum_prod_type,one,← Finset.mul_sum,sum_mark]
  have two (i : I) : (-1/2:ℝ) * (mark i x - mark i y) * (D i x - D i y) =
      (-1/2:ℝ) * ((D i x - D i y) * (mark i x - mark i y)) := by ring
  simp_rw [two]
  rw [← Finset.mul_sum,sum_mark (fun i => D i x - D i y),hz,hz,hs y x]
  ring

def cutOperator (b : OrthonormalBasis I ℂ G) (p : I × I × Fin 3) : G →ₗ[ℂ] G :=
  if p.2.2 = 0 then outer (b p.1) (b p.1) else
  if p.2.2 = 1 then outer (b p.2.1) (b p.2.1) else
  outer (b p.1) (b p.1) + outer (b p.2.1) (b p.2.1)

omit [DecidableEq I] in
theorem cut_symm (b : OrthonormalBasis I ℂ G) (p : I × I × Fin 3) :
    (cutOperator b p).IsSymmetric := by
  have h (i : I) : (outer (b i) (b i)).IsSymmetric := outer_flip _ _
  unfold cutOperator
  split
  · exact h _
  split
  · exact h _
  exact (h _).add (h _)

theorem cut_eigen (b : OrthonormalBasis I ℂ G) (p : I × I × Fin 3) (x : I) :
    cutOperator b p (b x) = (cutValue p x : ℂ) • b x := by
  have h (i : I) : outer (b i) (b i) (b x) = (mark i x : ℂ) • b x := by
    rw [outer_apply]
    by_cases hi : x = i
    · subst x
      simp [mark,normed_inner (b.orthonormal.1 i)]
    · simp [mark,hi,b.orthonormal.inner_eq_zero (Ne.symm hi)]
  unfold cutOperator cutValue
  split
  · exact h _
  split
  · exact h _
  rw [LinearMap.add_apply,h,h,Complex.ofReal_add,add_smul]

end PolarTest
