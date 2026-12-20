import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar identities and implications from Contact-Lifetimes.tex.
   The PDE estimates, Gaussian translations and measure arguments
   require separate mathematical review. -/
namespace ContactLifetimes

theorem time_increment (u v w M : ℝ) (hi : v-u ≤ M) (hf : u-w ≤ M) :
    v-w ≤ 2*M := by linarith

theorem advance_barrier (A C c B : ℝ)
    (ha : A ≤ B/2) (hc : C*c ≤ B/2) : A+C*c ≤ B := by linarith

theorem profile_value (x y : ℝ) (h : x = 5*y) :
    4*x = 5*(x-y) := by linarith

theorem profile_slope (v b : ℝ) (h : v^4 = 5*b^4) :
    4*v^5 = 5*v*(4*b^4) := by
  calc
    4*v^5 = 4*v*v^4 := by ring
    _ = _ := by rw [h]; ring

theorem integrated_deficit : ((2:ℝ)^5-1)/5 = 31/5 := by norm_num

theorem radial_laplacian (p : ℝ) (h : p = -1/2) :
    p*(p-1)+2*p = -1/4 := by rw [h]; norm_num

theorem composed_curvature (c H G L : ℝ) (hc : 0 ≤ c) :
    4*c*H*L ≤ 4*c*H*L+20*c*G^2 := by
  linarith [mul_nonneg hc (sq_nonneg G)]

theorem hessian_powers :
    (5:ℝ)/2-5/2=0 ∧ (6:ℝ)/2-2*(3/2)=0 := by norm_num

theorem shell_amplitude : ((-5:ℝ)/2)+2 = -1/2 := by norm_num

theorem nested_deficit (p c d D : ℝ)
    (hp : 1-p ≤ d) (hc : D ≤ 1-c) (h : d ≤ D) :
    c ≤ p := by linarith

theorem gap_scale (r z : ℝ) (hr : 0 < r) (hz : 8192*z = 16*r) :
    z < r/256 := by linarith

theorem chain_combination (a b c p q r : ℝ) :
    a*p+b*q+c*r = a*(p-q)+(a+b)*(q-r)+(a+b+c)*r := by ring

theorem chain_step (t x M a : ℝ) (ht : 0 ≤ t) (hx : x ≤ M) :
    a+t*x ≤ a+t*M := by linarith [mul_le_mul_of_nonneg_left hx ht]

theorem center_value (a b B : ℝ) (ha : a ≤ B) (hb : -B ≤ b) :
    a-b ≤ 2*B := by linarith

theorem residual_top (B b x : ℝ)
    (h : x ≤ B) (hb : b = B/2) : x-b ≤ B/2 := by linarith

theorem residual_positive (B b : ℝ) (h : 0 < B) (hb : b = B/2) :
    0 < B-b := by linarith

theorem parameter_width (c eps b a : ℝ)
    (hc : 0 < c) (h : c*b < 2*eps) (ha : a ≤ 4*b) :
    c*a < 8*eps := by linarith [mul_le_mul_of_nonneg_left ha hc.le]

theorem weighted_cost (x y : ℝ) :
    (x+y)^2 ≤ 2*x^2+2*y^2 := by linarith [sq_nonneg (x-y)]

theorem gaussian_cost (x y : ℝ) :
    x*y ≤ x^2/2+y^2/2 := by linarith [sq_nonneg (x-y)]

theorem bump_rescale : ((-3:ℝ)/2-2)+3 = -1/2 := by norm_num

theorem density_scaling (alpha d : ℝ) (h : alpha+d=3) :
    d-2-3 = -2-alpha := by linarith

theorem insertion_power (alpha d h : ℝ) (hd : d=3-alpha) :
    3-(alpha+h)=d-h := by linarith

theorem temporal_split (d h z : ℝ) (hz : z*h=1) :
    1+z*(d-h)=z*d := by linarith

theorem holder_union (m beta gamma : ℝ) :
    (1+(m-1)*beta)-1-m*gamma = m*(beta-gamma)-beta := by ring


theorem spatial_energy (D : ℝ) : 2-(3-D)-D = -1 := by ring

theorem spatial_union (D m e : ℝ) :
    3+(m-1)*D-3-m*(D-e) = m*e-D := by ring

theorem kernel_completion (x y z : ℝ) :
    (x-z)^2 - 4*(y-z)^2 ≤ 4/3*(x-y)^2 := by
  linarith [sq_nonneg (x-4*y+3*z)]

theorem upper_height (U V Q P M : ℝ)
    (h : U - V ≤ M) :
    U - (V + Q - P - M - 1) ≤ 2*M + P - Q + 1 := by linarith


theorem cylinder_start (t s r : ℝ)
    (hs : t/2-2*(r/2)^2 ≤ s) :
    t/2-2*r^2 ≤ s-r^2 := by linarith [sq_nonneg r]

theorem attenuation_defect (z l : ℝ) (hz : (7+l)*z = l) :
    -7*z+l*(1-z)=0 := by linarith

theorem barrier_min (z p q : ℝ)
    (hz : 0 ≤ z) (hp : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    1-z ≤ 1-z*(p*q) := by
  have h : p*q ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hp hq]
  linarith [mul_le_mul_of_nonneg_left h hz]

theorem barrier_terminal (z v : ℝ)
    (hz : 0 ≤ z) (hv : v ≤ 1/4) :
    1-z*(1-v) ≤ 1-3*z/4 := by
  linarith [mul_le_mul_of_nonneg_left hv hz]

theorem barrier_interval (z : ℝ) (hp : 0 < z) (hu : z < 1) :
    0 < 1-3*z/4 ∧ 1-3*z/4 < 1 := by constructor <;> linarith

theorem increment_size (M r u w : ℝ)
    (hu : u ≤ M*r) (hw : w ≤ r) : u+w ≤ (M+1)*r := by linarith

theorem radius_balance (h k : ℝ) (hh : h=1/2-k) :
    h+k=1/2 := by linarith

theorem iteration_closed (a r v : ℝ)
    (ha : 0 ≤ a) (hv : v ≤ r) : a*v ≤ a*r :=
  mul_le_mul_of_nonneg_left hv ha

theorem suffix_width (W C a b eps : ℝ)
    (hc : 0 ≤ C) (hw : a*W ≤ 4*b)
    (hb : C*b < 2*eps) : C*a*W < 8*eps := by
  linarith [mul_le_mul_of_nonneg_left hw hc]

theorem graph_dense (d h : ℝ) :
    d+(1-h)*1 = d+1-h := by ring

theorem graph_sparse (d h beta : ℝ) (hbeta : h*beta=d) :
    d+(1-h)*beta=beta := by linarith

theorem graph_order (d h : ℝ) (hd : h ≤ d) (hh : h ≤ 1) :
    h*(d+1-h) ≤ d := by linarith [mul_nonneg (sub_nonneg.mpr hd)
                                                       (sub_nonneg.mpr hh)]

theorem rough_dense (d h xi : ℝ) (hxi : h < xi) :
    d+1-xi < d+1-h := by linarith

theorem rough_sparse (d h xi beta : ℝ)
    (hb : h*beta=d) (hxi : h < xi) (hp : 0 < beta) :
    d < xi*beta := by linarith [mul_lt_mul_of_pos_right hxi hp]


theorem packing_moment (m : ℝ) :
    (2*m-1)/2+1/2=m ∧ ((2*m-1)-1)/2=m-1 := by
  constructor <;> linarith

theorem packing_tail (m k : ℝ)
    (hk : 0 < k) (hc : 2*m*k ≤ 1) :
    k*(m-1/2) < 1/2 := by linarith

theorem tail_summable (c l : ℝ) (hc : 0 ≤ c) (hc' : c < 1/2)
    (hl : l ≤ 1) : c*l-1/2 < 0 := by
  linarith [mul_le_mul_of_nonneg_left hl hc]

theorem interval_separation (s t a b e : ℝ)
    (he : 0 < e) (hs : s+2*e ≤ t)
    (ha : a ≤ e) (hb : b = s+a) : b < t := by linarith

theorem ball_moment_balance (d h m : ℝ) :
    3+(m-1)*(d-h)+(1+m-1)-m=3+(m-1)*(d-h) := by ring

theorem spatial_pair_sum (d h : ℝ) :
    3+(2-1)*(d-h)-3=d-h := by ring

theorem heat_rise (a u v M r : ℝ)
    (hu : u ≤ M*r) (hv : v ≤ r) (ha : a ≤ u+v) :
    a ≤ (M+1)*r := by linarith

end ContactLifetimes

#print axioms ContactLifetimes.time_increment
#print axioms ContactLifetimes.advance_barrier
#print axioms ContactLifetimes.profile_value
#print axioms ContactLifetimes.profile_slope
#print axioms ContactLifetimes.integrated_deficit
#print axioms ContactLifetimes.radial_laplacian
#print axioms ContactLifetimes.composed_curvature
#print axioms ContactLifetimes.hessian_powers
#print axioms ContactLifetimes.shell_amplitude
#print axioms ContactLifetimes.nested_deficit
#print axioms ContactLifetimes.gap_scale
#print axioms ContactLifetimes.chain_combination
#print axioms ContactLifetimes.chain_step
#print axioms ContactLifetimes.center_value
#print axioms ContactLifetimes.residual_top
#print axioms ContactLifetimes.residual_positive
#print axioms ContactLifetimes.parameter_width
#print axioms ContactLifetimes.weighted_cost
#print axioms ContactLifetimes.gaussian_cost
#print axioms ContactLifetimes.bump_rescale
#print axioms ContactLifetimes.density_scaling
#print axioms ContactLifetimes.insertion_power
#print axioms ContactLifetimes.temporal_split
#print axioms ContactLifetimes.holder_union
#print axioms ContactLifetimes.spatial_energy
#print axioms ContactLifetimes.spatial_union
#print axioms ContactLifetimes.kernel_completion
#print axioms ContactLifetimes.upper_height
#print axioms ContactLifetimes.cylinder_start
#print axioms ContactLifetimes.attenuation_defect
#print axioms ContactLifetimes.barrier_min
#print axioms ContactLifetimes.barrier_terminal
#print axioms ContactLifetimes.barrier_interval
#print axioms ContactLifetimes.increment_size
#print axioms ContactLifetimes.radius_balance
#print axioms ContactLifetimes.iteration_closed
#print axioms ContactLifetimes.suffix_width
#print axioms ContactLifetimes.graph_dense
#print axioms ContactLifetimes.graph_sparse
#print axioms ContactLifetimes.graph_order
#print axioms ContactLifetimes.rough_dense
#print axioms ContactLifetimes.rough_sparse
#print axioms ContactLifetimes.packing_moment
#print axioms ContactLifetimes.packing_tail
#print axioms ContactLifetimes.tail_summable
#print axioms ContactLifetimes.interval_separation
#print axioms ContactLifetimes.ball_moment_balance
#print axioms ContactLifetimes.spatial_pair_sum
#print axioms ContactLifetimes.heat_rise
