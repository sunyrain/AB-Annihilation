import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Algebraic checks for Logarithmic-Freezing.tex. The probabilistic
   estimates, compactness and limits are outside this file. -/
namespace LogarithmicFreezing

theorem early_window (x y M : ℝ)
    (h1 : 7*M/8 ≤ x) (h2 : y ≤ M/8) : 3*M/4 ≤ x-y := by linarith

theorem uniform_cost (x y M : ℝ)
    (h1 : 3*M/4 ≤ x) (h2 : y ≤ M/4) : M/2 ≤ x-y := by linarith

theorem endpoint_interpolation (P q γ : ℝ)
    (h : γ*q*(P-1)=P-q) : γ*q*P+(1-γ)*q=P := by linarith

theorem endpoint_exponent (γ k p : ℝ) :
    γ-1-k*(p-1)/2 = -1+(γ-k*(p-1)/2) := by ring

theorem entropy_loss (H z n S M : ℝ)
    (h : H+n*z=n+S-M) (hM : 0 ≤ M) : H+n*z ≤ n+S := by linarith

theorem positive_difference (a b : ℝ) : a ≤ b+max (a-b) 0 := by
  linarith [le_max_left (a-b) (0 : ℝ)]

theorem differential_link (a b v w β f : ℝ)
    (ha : β*v = a-f) (hb : w = b-f) : a = β*v+b-w := by linarith

theorem heat_potential (a A b B v w f β : ℝ)
    (ha : β*v = A-a-f) (hb : w = B-b-f) :
    A-a = (β*v-w)+(B-b) := by linarith

theorem reverse_generator (a A b B β p d : ℝ)
    (h : A-a=p+B-b) (hd : d=β*(A-a)-(B-b)) :
    -p+d=(1-β)*(a-A) := by linarith

theorem early_integral (A a B b p q : ℝ)
    (h : A-a=q-p+B-b) (hB : 0 ≤ B) :
    a ≤ A+p-q+b := by linarith

theorem slow_heat_lag (q r v h : ℝ)
    (hq : 0 ≤ q) (hr : r ≤ 2*(1+q)) (hr' : 1+q ≤ r)
    (hv : 1 ≤ v) (hv' : v ≤ 2) (hh : 0 ≤ h) (hh' : h ≤ 1/4) :
    r/4 ≤ q+v-h ∧ q+v-h ≤ 2*r := by constructor <;> linarith

theorem martingale_margin :
    (2 : ℝ)*(9/10-4/5)=1/5 := by ring

theorem spatial_margin :
    (1 : ℝ)+2/3-(3/2)/2=11/12 := by ring

theorem smoothing_margin :
    (11 : ℝ)/12-9/10=1/60 := by ring

theorem logarithmic_margin :
    (3 : ℝ)/4-2/3=1/12 := by ring

theorem small_potential :
    (4 : ℝ)/5-3/4=1/20 := by ring

theorem path_lower (a A e β s J : ℝ)
    (hb : β ≤ 1/4) (hs : 0 ≤ s) (hA : s ≤ A) (he : -s/8 ≤ e)
    (hJ : J ≤ s/4) (h : (1-β)*a=(1-β)*A+e-J) :
    3*s/8 ≤ (1-β)*a := by
  linarith [mul_le_mul_of_nonneg_right hb hs,
    mul_le_mul_of_nonneg_left hA (show 0 ≤ 1-β by linarith)]

theorem spatial_smoothing (x y a b e f : ℝ)
    (hu : x ≤ a) (hl : b-e ≤ y) (hd : a-b ≤ f) :
    x-y ≤ e+f := by linarith

theorem bad_block (m E : ℝ)
    (hm : 1 ≤ m) (h : m^2 ≤ E) :
    m*(m^3+E) ≤ 2*E^2 := by
  have hp : 0 ≤ m := by linarith
  have he : 0 ≤ E := le_trans (sq_nonneg m) h
  have h' : m ≤ E := by linarith [mul_le_mul_of_nonneg_right hm hp]
  linarith [mul_self_le_mul_self (sq_nonneg m) h,
    mul_le_mul_of_nonneg_right h' he]

theorem absorb (M C D : ℝ) (hc : M ≤ C+D) (hd : D ≤ M/2) :
    M ≤ 2*C := by linarith

theorem recurrence_cutoff (a b x d : ℝ)
    (ha : a*b ≤ d) (hb : b*(x-a) ≤ d) :
    b*x ≤ 2*d := by linarith

theorem mean_equation (m f q : ℝ) :
    q*(m-q*f) = q*m-q^2*f := by ring

theorem rate_window (x y a b : ℝ)
    (h : b-a=x-y) : y=x+a-b := by linarith

theorem absolute_control (x : ℝ) : |x|=x+2*max (-x) 0 := by
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_left (by linarith : 0 ≤ -x)]
    ring
  · rw [abs_of_nonneg h, max_eq_right (by linarith : -x ≤ 0)]
    ring

theorem physical_transition (x c : ℝ)
    (h : x*c=1) : x*c^2=c := by
  linarith [congrArg (fun t => t*c) h]

theorem tilt_product (x a c : ℝ) (ha : c*a=x) :
    c*a^2=x*a := by
  linarith [congrArg (fun t => t*a) ha]

theorem entropy_full (c h z w m p e : ℝ) (hz : 0 ≤ z) (hc : 1 ≤ c)
    (hl : m+w ≤ z+e) :
    c*h+w+p ≤ c*(h+z)-m+p+e := by
  linarith [mul_le_mul_of_nonneg_right hc hz]

theorem entropy_restricted (c h z n u e : ℝ) (hc : 1 ≤ c)
    (hz : 0 ≤ z) (h1 : h=n+u-z) (h2 : u ≤ e) :
    z+c*h ≤ c*n+c*e := by
  linarith [mul_le_mul_of_nonneg_right hc hz,
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ c by linarith),
    congrArg (fun t => c*t) h1]

theorem entropy_gap (c h z n w u m e : ℝ) (hc : 1 ≤ c) (hz : 0 ≤ z)
    (h1 : h=n-z) (ht : w ≤ c*h+u*n) (hm : m ≤ z+w+e) :
    m ≤ (c+u)*n+e := by
  linarith [mul_le_mul_of_nonneg_right hc hz,
    congrArg (fun t => c*t) h1]

theorem disjoint_bands (x i r s : ℝ)
    (hr : r ≤ x+2*i) (hs : x+2*(i+1)-1 ≤ s) :
    r+1 ≤ s := by linarith

theorem inside_window (x i j r : ℝ)
    (hx : x ≤ 3) (hi : i ≤ j) (hr : r ≤ x+2*i) :
    r+1 ≤ 2*j+4 := by linarith

theorem annular_entropy_cost (x h L e : ℝ)
    (he : 0 ≤ e) (hl : 0 ≤ L) (hx : x^2 ≤ L*h)
    (hh : h ≤ e^2*L) : x ≤ e*L := by
  by_contra hc
  have hg : e*L < x := lt_of_not_ge hc
  have hp : 0 ≤ e*L := mul_nonneg he hl
  have hs : 0 < (x-e*L)*(x+e*L) := by
    exact mul_pos (sub_pos.mpr hg) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hh hl]

theorem holder_weights (a b c : ℝ)
    (ha : b=1-2*a) (hc : c=a) : a+b+c=1 := by linarith

theorem subtract_sides (u v w e d : ℝ)
    (h : u+v+w ≤ e) (hu : -d ≤ u) (hw : -d ≤ w) :
    v ≤ e+2*d := by linarith

end LogarithmicFreezing

#print axioms LogarithmicFreezing.early_window
#print axioms LogarithmicFreezing.uniform_cost
#print axioms LogarithmicFreezing.endpoint_interpolation
#print axioms LogarithmicFreezing.endpoint_exponent
#print axioms LogarithmicFreezing.entropy_loss
#print axioms LogarithmicFreezing.positive_difference
#print axioms LogarithmicFreezing.differential_link
#print axioms LogarithmicFreezing.heat_potential
#print axioms LogarithmicFreezing.reverse_generator
#print axioms LogarithmicFreezing.early_integral
#print axioms LogarithmicFreezing.slow_heat_lag
#print axioms LogarithmicFreezing.martingale_margin
#print axioms LogarithmicFreezing.spatial_margin
#print axioms LogarithmicFreezing.smoothing_margin
#print axioms LogarithmicFreezing.logarithmic_margin
#print axioms LogarithmicFreezing.small_potential
#print axioms LogarithmicFreezing.path_lower
#print axioms LogarithmicFreezing.spatial_smoothing
#print axioms LogarithmicFreezing.bad_block
#print axioms LogarithmicFreezing.absorb
#print axioms LogarithmicFreezing.recurrence_cutoff
#print axioms LogarithmicFreezing.mean_equation
#print axioms LogarithmicFreezing.rate_window
#print axioms LogarithmicFreezing.absolute_control
#print axioms LogarithmicFreezing.physical_transition
#print axioms LogarithmicFreezing.tilt_product
#print axioms LogarithmicFreezing.entropy_full
#print axioms LogarithmicFreezing.entropy_restricted
#print axioms LogarithmicFreezing.entropy_gap
#print axioms LogarithmicFreezing.disjoint_bands
#print axioms LogarithmicFreezing.inside_window
#print axioms LogarithmicFreezing.annular_entropy_cost
#print axioms LogarithmicFreezing.holder_weights
#print axioms LogarithmicFreezing.subtract_sides
