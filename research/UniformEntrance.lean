import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Scalar identities and comparisons in Uniform-Entrance.tex.
   This file checks finite algebra. The analytic inputs and field limits require review. -/
namespace UniformEntrance

/-- Polynomial in the logarithmic heat slope equation, centered at the slope. -/
theorem slope_identity (X L : ℝ) :
    X^2-(1+L)*X-(X+2) = (X-L)^2+(L-2)*(X-L)-2*L-2 := by
  ring

theorem first_contact {r e : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/7) (he : e < 7) :
    -1+r*e < 0 := by
  rcases eq_or_lt_of_le hr with h|h
  · subst r
    norm_num
  · linarith only [hr', mul_lt_mul_of_pos_left he h]

/-- Missed volume at a drop in the average. The Cauchy inequality is an input. -/
theorem retained_fraction {fraction mass : ℝ} (hm : 1/2 ≤ mass)
    (hc : mass^2 ≤ fraction*(2*10^6)^2) :
    (1:ℝ)/10^14 ≤ fraction := by
  nlinarith only [hm, hc, sq_nonneg (mass-1/2)]

theorem pair_square (a b c d : ℝ) (ha : 0 ≤ a+b) (hc : 0 ≤ c+d) :
    (a*b+c*d)/2 ≤ ((a+b+c+d)/2)^2/2 := by
  nlinarith only [sq_nonneg (a-b), sq_nonneg (c-d), mul_nonneg ha hc]

/-- Correcting the four-environment average recovers a half-square. -/
theorem corrected_total {n l x y m m' : ℝ} (hn : n=(x+y)/2)
    (hl : 4*n*l = (x-y)^2) (hm : m ≤ x^2/2) (hm' : m' ≤ y^2/2) :
    n*(n+l)/2 ≤ n*(n+l)-(m+m')/2 := by
  subst n
  linarith only [hl, hm, hm']

theorem correction_size {n l ρ d : ℝ} (hn : 0 < n)
    (hl : 4*n*l = d^2) (hd : d^2 ≤ (2*n*ρ)^2)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) :
    l ≤ n*ρ := by
  have hs : ρ^2 ≤ ρ := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr')]
  apply le_of_mul_le_mul_left _ hn
  linarith only [hl, hd, mul_le_mul_of_nonneg_left hs (sq_nonneg n)]

theorem tilt_square {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 2) (x y : ℝ) :
    -x^2 - 2*d*x*y -(32-d)*y^2 ≤ 0 := by
  have h : d^2+d ≤ 32 := by
    nlinarith only [hd', mul_nonneg hd (sub_nonneg.mpr hd')]
  linarith only [sq_nonneg (x+d*y), mul_le_mul_of_nonneg_right h (sq_nonneg y)]

theorem adjoint_bound {N M F : ℝ} (hN : 0 ≤ N) (hF : 0 ≤ F)
    (hM : M ≤ 17*N/12+F)
    (h : N^2/2 ≤ 1/3*N*M+17/12*N*F) :
    N ≤ 63*F ∧ 2*M ≤ 181*F := by
  have hn : N ≤ 63*F := by
    by_contra! hn
    have hp : 0 < N := by linarith
    nlinarith only [h, mul_le_mul_of_nonneg_left hM hN,
      mul_lt_mul_of_pos_left hn hp, mul_nonneg hN hF]
  exact ⟨hn, by linarith⟩

theorem remove_tilt (r : ℝ) :
    -r^2/256+r/64 ≤ -r^2/512+1/32 := by
  nlinarith only [sq_nonneg (r-4)]

/-- The moment exponents before taking the pth root. -/
theorem partition_exponents (p m : ℝ) :
    2*(m-1)+(p-2*m)=p-2 ∧
    (p/2)*(2*(m-1))+(p-2*m)=m*(p-2) := by
  constructor <;> ring

end UniformEntrance

#print axioms UniformEntrance.slope_identity
#print axioms UniformEntrance.first_contact
#print axioms UniformEntrance.retained_fraction
#print axioms UniformEntrance.pair_square
#print axioms UniformEntrance.corrected_total
#print axioms UniformEntrance.correction_size
#print axioms UniformEntrance.tilt_square
#print axioms UniformEntrance.adjoint_bound
#print axioms UniformEntrance.remove_tilt
#print axioms UniformEntrance.partition_exponents
