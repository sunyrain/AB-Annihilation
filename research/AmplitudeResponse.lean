import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Selected scalar implications of Amplitude-Response.tex. The derivative of
   the stochastic field and uniform analytic estimates are not formalized. -/
namespace AmplitudeResponse

theorem sign_kept {u v t : ℝ} (hu : t < u) (h : |v-u| < t) : 0 < v := by
  linarith only [hu, (abs_lt.mp h).1]

theorem sign_kept_neg {u v t : ℝ} (hu : u < -t) (h : |v-u| < t) : v < 0 := by
  linarith only [hu, (abs_lt.mp h).2]

theorem positive_support {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    v-u ≤ |v|-|u| := by
  rw [abs_of_nonneg hu]
  linarith only [le_abs_self v]

theorem negative_support {u : ℝ} (hu : u ≤ 0) (v : ℝ) :
    -(v-u) ≤ |v|-|u| := by
  rw [abs_of_nonpos hu]
  linarith only [neg_le_abs v]

theorem overlap_gain {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/4) :
    1/2 ≤ (1/2+a)*(1-a) := by
  nlinarith only [mul_nonneg ha (show 0 ≤ 1/2-a by linarith)]

theorem secant_bound {a b s : ℝ} (ha : a ≤ b) (h : |s| ≤ 1) :
    a ≤ (a+b)/2+(a-b)/2*s ∧ (a+b)/2+(a-b)/2*s ≤ b := by
  obtain ⟨hs, ht⟩ := abs_le.mp h
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ht)]
  · linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hs)]

theorem flux_derivative (a b c d u v s : ℝ) (h : |v|-|u| = s*(v-u)) :
    ((a+c+b+d)/2*v+(a+c-(b+d))/2*|v|) - ((a+b)/2*u+(a-b)/2*|u|) =
    ((a+c+b+d)/2+(a+c-(b+d))/2*s)*(v-u)+(c+d)/2*u+(c-d)/2*|u| := by
  have hw := congrArg (fun x : ℝ => (a+c-(b+d))*x) h
  dsimp only at hw
  linarith only [hw]

theorem change_of_coefficient (a b c d s t : ℝ) :
    ((a+c+b+d)/2+(a+c-(b+d))/2*s) - ((a+b)/2+(a-b)/2*t) =
    (c+d)/2+(c-d)/2*s+(a-b)/2*(s-t) := by ring

theorem tangent_remainder (a b x w y : ℝ) :
    a*x+y-(b*w+y) = b*(x-w)+(a-b)*x := by ring

theorem change_of_tangent (a b x w y z : ℝ) :
    a*x+y-(b*w+z) = b*(x-w)+(a-b)*x+(y-z) := by ring

theorem symmetry_derivative {a c p q : ℝ} (h : a*p+a*q = -c) (he : p = q) :
    a*p = -c/2 := by
  subst q
  linarith

theorem fixed_mean (r u : ℝ) :
    ((1+r)+(1-r))/2*u+((1+r)-(1-r))/2*|u| = u+r*|u| := by ring

theorem slope_product (s t p w : ℝ) :
    s*p-t*w = s*(p-w)+(s-t)*w := by ring

theorem double_variation (w r g p e : ℝ) (h : p = w+r*g+e) (f : ℝ) :
    p+r*(g+f) - (w+2*r*g) = e+r*f := by rw [h]; ring

theorem quadratic_step (g a b r h : ℝ) :
    (g+(r+h)*a+(r+h)^2*b)-(g+r*a+r^2*b)-h*(a+2*r*b) = h^2*b := by ring

theorem derivative_squeeze {x y a b e t : ℝ} (ht : 0 < t)
    (hp : t*x ≤ a+e*t) (hm : -(t*x) ≤ b+e*t)
    (hu : a ≤ t*y+e*t) (hl : b ≤ -(t*y)+e*t) : |x-y| ≤ 2*e := by
  rw [abs_le]
  constructor
  · by_contra! h
    linarith only [hm, hl, mul_lt_mul_of_pos_left h ht]
  · by_contra! h
    linarith only [hp, hu, mul_lt_mul_of_pos_left h ht]

theorem positive_gap {k : ℝ} (hk : 2509/10000 < k) : 9/5000 < 2*k-1/2 := by
  linarith

theorem strictly_increasing {g r h y : ℝ} (hr : 0 < r) (hk : h < g)
    (he : |y-g*r| ≤ h*r) : 0 < y := by
  linarith only [(abs_le.mp he).1, mul_lt_mul_of_pos_right hk hr]

#print axioms sign_kept
#print axioms sign_kept_neg
#print axioms positive_support
#print axioms negative_support
#print axioms overlap_gain
#print axioms secant_bound
#print axioms flux_derivative
#print axioms change_of_coefficient
#print axioms tangent_remainder
#print axioms change_of_tangent
#print axioms symmetry_derivative
#print axioms fixed_mean
#print axioms slope_product
#print axioms double_variation
#print axioms quadratic_step
#print axioms derivative_squeeze
#print axioms positive_gap
#print axioms strictly_increasing

end AmplitudeResponse
