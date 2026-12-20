import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Scalar identities and comparisons in Local-Deficit.tex.
   This file checks finite algebra. The analytic inputs and field limits require review. -/
namespace LocalDeficit

/-- The rational derivative after setting t = tanh(w). -/
theorem profile_param (a t v : ℝ) (hv : (1+2*a^2)*v=2*(1-t^2)) :
    (1+2*a^2)*(1-t^2+(1-a^2)*v) = 3*(1-t^2) := by
  linarith only [congrArg (fun z => (1-a^2)*z) hv]

theorem profile_alpha (a t : ℝ) :
    (1+a*t)^2-(a+t)^2 = (1-a^2)*(1-t^2) := by
  ring

theorem profile_curvature (a : ℝ) :
    1-a^2-(1-a^2)*(1+2*a^2)/3 = (2/3)*(1-a^2)^2 := by
  ring

theorem reaction_slope {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : t ≤ 2*a) :
    0 ≤ (2*a-2*t)*(1-a^2)+2*a*(1+2*a^2) := by
  have h : 0 ≤ 1-a^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right ht h, mul_nonneg ha (sq_nonneg a)]

theorem skew_control {b β γ : ℝ} (hb : b=(2/3)*β^2)
    (hg : 0 ≤ β*γ) (hg' : β*γ ≤ 1) :
    (97*β-b*γ)^2 ≤ 97^2*β^2 := by
  have hl : 0 ≤ (2/3)*(β*γ) := by linarith
  have hr : 0 ≤ 194-(2/3)*(β*γ) := by linarith
  subst b
  linarith only [mul_nonneg (sq_nonneg β) (mul_nonneg hl hr)]

theorem positive_pairing {a b c : ℝ} (ha : 0 < a) (hd : c^2 ≤ 4*a*b)
    (x y : ℝ) : 0 ≤ a*x^2 + c*x*y + b*y^2 := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*a by linarith)
  nlinarith only [sq_nonneg (2*a*x+c*y), mul_le_mul_of_nonneg_right hd (sq_nonneg y)]

/-- Symmetrization in the inverse-moment Hessian coordinates. -/
theorem hessian_coercive {b r α β γ : ℝ} (hb : b=(2/3)*β^2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/7)
    (ha : -1 ≤ α) (hi : α^2 + β*γ = 1)
    (hg : (97*β-b*γ)^2 ≤ 97^2*β^2) (x y : ℝ) :
    (97*x^2+b*y^2)/8 ≤
      97*x*((1+r*α)*x+r*β*y)+b*y*(r*γ*x+(1-r*α)*y) := by
  have hr2 : r^2 ≤ 1/49 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 1/7+r by linarith)]
  have ha' : 0 < 97*(7/8+r*α) := by
    nlinarith only [hr', mul_le_mul_of_nonneg_left ha hr]
  have h₁ : r^2*(97*β-b*γ)^2 ≤ (1/49)*(97^2*β^2) := by
    exact mul_le_mul hr2 hg (sq_nonneg _) (by norm_num)
  have h₂ : r^2*b ≤ 1/49*b := by
    exact mul_le_mul_of_nonneg_right hr2 (by linarith only [hb, sq_nonneg β])
  have hd : (r*(97*β+b*γ))^2 ≤ 4*(97*(7/8+r*α))*(b*(7/8-r*α)) := by
    have he : 4*(97*(7/8+r*α))*(b*(7/8-r*α)) - (r*(97*β+b*γ))^2 =
        4*97*b*((7/8)^2-r^2*(α^2+β*γ))-r^2*(97*β-b*γ)^2 := by ring
    rw [hi] at he
    linarith only [he,h₁,h₂,hb,sq_nonneg β]
  linarith only [positive_pairing ha' hd x y]

theorem flux_bound {α β x y : ℝ} (ha : α^2 ≤ 1) :
    (α*x+β*y)^2 ≤ 8/5*(97*x^2+(2/3)*β^2*y^2) := by
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg x),
    sq_nonneg (15*α*x-β*y), sq_nonneg x]

theorem weighted_flux {r u G : ℝ} (hr : r^2 ≤ 1/49) (hu : u^2 ≤ (8/5)*G)
    (x y : ℝ) : -12*G*x^2+96*r*u*x*y ≤ 7*y^2 := by
  have hg : 0 ≤ G := by nlinarith only [hu, sq_nonneg u]
  have hd : (-96*r*u)^2 ≤ 4*7*(12*G) := by
    nlinarith only [mul_le_mul hr hu (sq_nonneg u) (by norm_num), hg]
  linarith only [positive_pairing (by norm_num : (0:ℝ)<7) hd y x]

theorem potential_cap :
    (1:ℝ)/10^5 + 20*(15*(151/200)^48)^2 + 4*(15*(151/200)^48) < 1/5000 := by
  norm_num

theorem near_small (x : ℝ) :
    (1+1/8192+1/5000)*x + (6/5)*(1/5000)+(1/5000)^2/(1/1000)-1
      ≤ (2*(67/100)-1)*x^2 := by
  linarith only [sq_nonneg (x-3/2), sq_nonneg (x-1)]

theorem far_small {d g q φ : ℝ} (hd : d ≤ g) (hg : 0 ≤ g)
    (hf : 0 ≤ φ) (hf' : φ ≤ 1/5000) (hq : 3/2 ≤ q) :
    (1+1/8192+1/5000)*g+d*φ ≤ (67/100)*q*g := by
  linarith only [mul_le_mul_of_nonneg_right hd hf, mul_le_mul_of_nonneg_left hf' hg,
    mul_le_mul_of_nonneg_right hq hg, hg]

theorem shifted_mean (c e φ ψ m : ℝ) :
    2*(c+φ)*e-m = 2*(c+φ)*(e+ψ)-(m+φ*e+ψ*(c+φ))-ψ*(c+φ)+φ*e := by
  ring

theorem mixed_absorption (φ h B : ℝ) :
    2*φ*h*B ≤ B^2/1000+1000*φ^2*h^2 := by
  linarith only [sq_nonneg (B-1000*φ*h)]

theorem product_defect (g j u v : ℝ) :
    (g*u+j*v)*(g*u^2+j*v^2)-g*j*u*v*(u+v)^2 =
     (g*u^2-j*v^2)^2 + g^2*u^3*(1-u) + j^2*v^3*(1-v) +
       g*j*u*v*(u*(1-u)+v*(1-v)) := by
  ring

theorem product_bound {g j u v : ℝ} (hg : 0 ≤ g) (hj : 0 ≤ j)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h₁ : u ≤ 1) (h₂ : v ≤ 1) :
    g*j*u*v*(u+v)^2 ≤ (g*u+j*v)*(g*u^2+j*v^2) := by
  apply sub_nonneg.mp
  rw [product_defect]
  have h := sub_nonneg.mpr h₁
  have k := sub_nonneg.mpr h₂
  exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hu _)) h))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hv _)) k))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hg hj) hu) hv)
        (add_nonneg (mul_nonneg hu h) (mul_nonneg hv k)))

theorem quotient_defect (u v l : ℝ) :
    (1-l)*(u-v)^2 + l*u*v*(u+v)^2 - u*v*(u^2+v^2) =
       (1-l)*(1-u*v)*(u-v)^2+(4*l-2)*u^2*v^2 := by
  ring

theorem quotient_positive {g j u v l : ℝ} (hg : 0 ≤ g) (hj : 0 ≤ j)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h₁ : u ≤ 1) (h₂ : v ≤ 1)
    (hl : 1/2 ≤ l) (hl' : l ≤ 1) :
    0 ≤ g*j*((1-l)*(u-v)^2-u*v*(u^2+v^2)) + l*(g*u+j*v)*(g*u^2+j*v^2) := by
  have huv : u*v ≤ 1 := by nlinarith
  have h : 0 ≤ (1-l)*(u-v)^2+l*u*v*(u+v)^2-u*v*(u^2+v^2) := by
    rw [quotient_defect]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _))
  linarith only [mul_nonneg (mul_nonneg hg hj) h,
    mul_le_mul_of_nonneg_left (product_bound hg hj hu hv h₁ h₂) (by linarith : 0 ≤ l)]

theorem common_lower (A B l : ℝ) :
    4*A*B-l*(A^2+B^2)+2*(1-l)*A*B =
      (3/2-l)*(A+B)^2-(3/2)*(A-B)^2 := by
  ring

theorem integrated_estimate {P Y : ℝ} (hp : 0 ≤ P)
    (h : (8295/10000)*Y^2 ≤ (15005/10000)*P^2) : Y ≤ 1346/1000*P := by
  by_contra! h'
  have h₁ : 0 < Y+1346/1000*P := by linarith
  linarith only [h, mul_pos (sub_pos.mpr h') h₁, sq_nonneg P]

theorem contraction {P Y X R : ℝ} (hp : 0 ≤ P) (hy : Y ≤ 1346/1000*P)
    (h : P ≤ 734/1000*Y + R/600) (hx : X ≤ P+Y) : X ≤ 2/5*R := by
  linarith

end LocalDeficit

#print axioms LocalDeficit.profile_param
#print axioms LocalDeficit.profile_alpha
#print axioms LocalDeficit.profile_curvature
#print axioms LocalDeficit.reaction_slope
#print axioms LocalDeficit.skew_control
#print axioms LocalDeficit.positive_pairing
#print axioms LocalDeficit.hessian_coercive
#print axioms LocalDeficit.flux_bound
#print axioms LocalDeficit.weighted_flux
#print axioms LocalDeficit.potential_cap
#print axioms LocalDeficit.near_small
#print axioms LocalDeficit.far_small
#print axioms LocalDeficit.shifted_mean
#print axioms LocalDeficit.mixed_absorption
#print axioms LocalDeficit.product_defect
#print axioms LocalDeficit.product_bound
#print axioms LocalDeficit.quotient_defect
#print axioms LocalDeficit.quotient_positive
#print axioms LocalDeficit.common_lower
#print axioms LocalDeficit.integrated_estimate
#print axioms LocalDeficit.contraction
