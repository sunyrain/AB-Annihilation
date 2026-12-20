import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Scalar implications in Signed-Time.tex. Integrals, field estimates and
   the spectral representation are mathematical hypotheses of these checks. -/
namespace SignedTime

theorem reaction_gap (z : ℝ) :
    (1-z^2/3)^2 - (1-z^2)*(1+z^2/3) = 4*z^4/9 := by
  ring

theorem transformed_involution (z : ℝ) :
    ((z + z^3)/3)^2 + (1+2*z^2/9+z^4/9)*(1-z^2) = (1-z^2/3)^2 := by
  ring

theorem skew_control {b β γ : ℝ} (hb : 4/9 ≤ b) (hb' : b ≤ 2/3)
    (hx : 1 ≤ β) (hx' : β ≤ 2) (hy : 0 ≤ γ) (hy' : γ ≤ 1) :
    (97*β-b*γ)^2 ≤ 194^2 := by
  have h : 0 ≤ b*γ := mul_nonneg (by linarith) hy
  have g : b*γ ≤ 2/3 := by nlinarith only [hb', mul_le_mul_of_nonneg_left hy' (by linarith : 0 ≤ b)]
  have i : 0 ≤ 194-(97*β-b*γ) := by linarith
  have j : 0 ≤ 194+(97*β-b*γ) := by linarith
  nlinarith only [mul_nonneg i j]

theorem positive_pairing {a b c : ℝ} (ha : 0 < a) (hd : c^2 ≤ 4*a*b)
    (x y : ℝ) : 0 ≤ a*x^2 + c*x*y + b*y^2 := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*a by linarith)
  nlinarith only [sq_nonneg (2*a*x+c*y), mul_le_mul_of_nonneg_right hd (sq_nonneg y)]

/-- Symmetrization in the inverse-moment Hessian coordinates. -/
theorem hessian_coercive {b r α β γ : ℝ} (hb : 4/9 ≤ b)
    (hr : 0 ≤ r) (hr' : r ≤ 1/17)
    (ha : -1 ≤ α) (hi : α^2 + β*γ = 1)
    (hg : (97*β-b*γ)^2 ≤ 194^2) (x y : ℝ) :
    (97*x^2+b*y^2)/8 ≤
      97*x*((1+r*α)*x+r*β*y)+b*y*(r*γ*x+(1-r*α)*y) := by
  have hr2 : r^2 ≤ 1/289 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 1/17+r by linarith)]
  have ha' : 0 < 97*(7/8+r*α) := by
    nlinarith only [hr', mul_le_mul_of_nonneg_left ha hr]
  have h₁ : r^2*(97*β-b*γ)^2 ≤ (1/289)*194^2 := by
    exact mul_le_mul hr2 hg (sq_nonneg _) (by norm_num)
  have h₂ : 4*97*(4/9)*((7/8)^2-1/289) ≤ 4*97*b*((7/8)^2-r^2) := by
    apply mul_le_mul
    · linarith
    · linarith
    · norm_num
    · linarith
  have hd : (r*(97*β+b*γ))^2 ≤ 4*(97*(7/8+r*α))*(b*(7/8-r*α)) := by
    have he : 4*(97*(7/8+r*α))*(b*(7/8-r*α)) - (r*(97*β+b*γ))^2 =
        4*97*b*((7/8)^2-r^2*(α^2+β*γ))-r^2*(97*β-b*γ)^2 := by ring
    rw [hi] at he
    linarith only [he,h₁,h₂]
  linarith only [positive_pairing ha' hd x y]

theorem flux_bound {a b x y : ℝ} (ha : a^2 ≤ x^2) (hb : b^2 ≤ 4*y^2)
    {c : ℝ} (hc : 4/9 ≤ c) :
    (a+b)^2 ≤ 10*(97*x^2+c*y^2) := by
  nlinarith only [ha, hb, sq_nonneg (3*a-b/3), sq_nonneg x,
    mul_le_mul_of_nonneg_right hc (sq_nonneg y)]

/-- Absorb the differentiated weight by the positive Hessian pairing. -/
theorem weighted_flux {r u G : ℝ} (hr : r^2 ≤ 1/289) (hu : u^2 ≤ 10*G)
    (x y : ℝ) : -12*G*x^2+96*r*u*x*y ≤ 7*y^2 := by
  have hg : 0 ≤ G := by nlinarith only [hu, sq_nonneg u]
  have hd : (-96*r*u)^2 ≤ 4*7*(12*G) := by
    nlinarith only [mul_le_mul hr hu (sq_nonneg u) (by norm_num), hg]
  linarith only [positive_pairing (by norm_num : (0:ℝ)<7) hd y x]

theorem quotient_shift (A P q h : ℝ) :
    -2*(A-q*h)*(A-P) ≤
      -2*A^2+2*A*P+2*q*h*A+P^2/3+3*q^2*h^2 := by
  linarith only [sq_nonneg (P+3*q*h)]

/-- Here a,b represent tg and tq. The inequality for 2ge-m is an input. -/
theorem quotient_residual (a b l p : ℝ) :
    a*(p+2*b) + (1+3*b)*b - (a+b)*(l-(a-b)) - a^2 =
    a*(p+2*b-l) + (1+2*b-l)*b := by
  ring

theorem off_exception {x a b : ℝ} (hx : 1431/1000 ≤ x) (ha : 0 ≤ a)
    (hb : b=43/200) :
    a*(1+1/4096+2*b-x) + (1+2*b-x)*b ≤ 0 := by
  subst b
  linarith only [hx, ha, mul_le_mul_of_nonneg_left hx ha]

theorem occupancy :
    (2:ℝ)*(1+8/(1-9993/10000))^2*(1431/2000)^96 < (17/10000)^2 := by
  norm_num

theorem averaged_loss :
    (1431:ℝ)/(500*(43/200))*(1021/1000)*(50/49-1)/(1-(49/50)/(9993/10000))*
        (17/10000+1/16)^2 < 3/50 := by
  norm_num

theorem max_square {X A P : ℝ} (hx : X^2 = max ((2*A-P)^2) (P^2)) :
    X^2 ≤ 4*A^2-4*A*P+2*P^2 := by
  rw [hx]
  apply max_le
  · linarith only [sq_nonneg P]
  · linarith only [sq_nonneg (2*A-P)]

/-- The mass of the two sign classes controls the ordered opposite-sign pairs. -/
theorem ordered_opposite (u v : ℝ) : u*v ≤ (u+v)^2/4 := by
  linarith only [sq_nonneg (u-v)]

theorem signed_cauchy {U E : ℝ} (he : E^2 ≤ (512/5/4)*(U^2)^2/4) :
    -(1012/100)/4*U^2 ≤ E := by
  by_contra! h
  have hp : 0 < -E + (1012/100)/4*U^2 := by linarith only [h, sq_nonneg U]
  have hq : 0 < -E - (1012/100)/4*U^2 := by linarith only [h]
  linarith only [he, mul_pos hp hq, sq_nonneg (U^2)]

theorem recent_norm {δ U V W : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/8)
    (hu : 0 ≤ U) (hv : V ≤ U) (hw : W ≤ (1012/100)/2*U) :
    δ*(V+W) ≤ 76/100*U := by
  linarith only [hu, mul_le_mul_of_nonneg_right hd' hu,
    mul_le_mul_of_nonneg_left hv hd, mul_le_mul_of_nonneg_left hw hd]

/-- A rational Young inequality with parameter 30 gives the same rounded
    margin as completing the square in the paper. -/
theorem recent_signed {δ U V W : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/8)
    (hw : W^2 ≤ (512/5)/4*U^2) :
    (44/25)*δ*((1012/100)/4*U^2 - V^2) +
       (34/75)*δ^2*(V+W)^2 ≤ (1-4*(3/50)-16/1000)*U^2 := by
  have h : (44/25)*((1012/100)/4*U^2-V^2) +
           (34/75)*δ*(V+W)^2 ≤ 8*(1-4*(3/50)-16/1000)*U^2 := by
    linarith only [mul_le_mul_of_nonneg_right hd' (sq_nonneg (V+W)), hw,
      sq_nonneg (30*V-W), sq_nonneg V, sq_nonneg U]
  linarith only [mul_le_mul_of_nonneg_left h hd,
    mul_le_mul_of_nonneg_right hd' (sq_nonneg U)]

theorem absorb {U R : ℝ} (hr : 0 ≤ R)
    (h : (16/1000)*U^2 ≤ (44/25+2*(76/100)*(34/75))*U*R/800 +
      (34/75)*R^2/800^2) :
    U ≤ R/4 := by
  by_contra! h'
  have hu : 0 < U := by linarith
  have h₁ : R < 4*U := by linarith
  linarith only [h, mul_lt_mul_of_pos_left h₁ hu,
    mul_le_mul_of_nonneg_right h₁.le hr, sq_nonneg U]

theorem contraction {S : ℝ} (hs : 0 ≤ S) (h : S ≤ (7/10)^2*S) :
    S = 0 := by
  linarith

end SignedTime

#print axioms SignedTime.reaction_gap
#print axioms SignedTime.transformed_involution
#print axioms SignedTime.skew_control
#print axioms SignedTime.positive_pairing
#print axioms SignedTime.hessian_coercive
#print axioms SignedTime.flux_bound
#print axioms SignedTime.weighted_flux
#print axioms SignedTime.quotient_shift
#print axioms SignedTime.quotient_residual
#print axioms SignedTime.off_exception
#print axioms SignedTime.occupancy
#print axioms SignedTime.averaged_loss
#print axioms SignedTime.max_square
#print axioms SignedTime.ordered_opposite
#print axioms SignedTime.signed_cauchy
#print axioms SignedTime.recent_norm
#print axioms SignedTime.recent_signed
#print axioms SignedTime.absorb
#print axioms SignedTime.contraction
