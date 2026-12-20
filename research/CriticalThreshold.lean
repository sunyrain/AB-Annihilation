import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar parts of Critical-Threshold.tex. The PDE comparisons, Gaussian
   estimates and dimension arguments are analytic inputs to these results. -/
namespace CriticalThreshold

theorem association_step (f₁ f₂ g₁ g₂ : ℝ)
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    f₁*g₂+f₂*g₁ ≤ f₁*g₁+f₂*g₂ := by
  linarith [mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg)]

theorem root_factor (beta path tail child joint : ℝ)
    (ht : beta*path ≤ tail) (hc : 0 ≤ child)
    (hj : tail*child ≤ joint) :
    beta*(path*child) ≤ joint := by
  rw [← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right ht hc) hj

theorem boundary_exponent (mass depth q : ℝ)
    (h : depth*q ≤ 6*depth-2*mass) (hd : 0 < depth) :
    q ≤ 6-2*mass/depth := by
  apply le_of_mul_le_mul_right _ hd
  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hd)]
  linarith

theorem unit_count (logmass depth q : ℝ)
    (h : q*depth ≤ 6*depth-2*logmass) (hd : 0 ≤ depth)
    (hq : 6 ≤ q) : logmass ≤ 0 := by
  linarith [mul_le_mul_of_nonneg_right hq hd]

theorem low_barrier (L K power source : ℝ)
    (hl : 96*K+power ≤ L) (hs : source ≤ power) :
    -L+source ≤ -(96*K) := by linarith

theorem local_submean (v h u lo hi radius : ℝ)
    (he : v=h+u) (hu : u ≤ hi) :
    v ≤ max (h+lo-radius) 0 + radius + (hi-lo) := by
  linarith [le_max_left (h+lo-radius) 0]

theorem supersolution_parent (H F lap b L R : ℝ)
    (hh : -(b/2) ≤ H) (hf : F ≤ 1)
    (hl : b+1+lap ≤ L) (hb : 0 ≤ b) :
    -L+R ≤ H-F-lap+R := by linarith

theorem rare_success (prob fail count levels : ℝ)
    (hf : fail ≤ prob/2) (hl : 0 ≤ levels)
    (hc : levels/2*(prob-fail) ≤ count) : levels*prob/4 ≤ count := by
  linarith [mul_le_mul_of_nonneg_left hf hl]

theorem selected_depth (N eps j m n : ℝ)
    (he : 0 ≤ eps) (hm : m=N-j) (hj : 0 ≤ j)
    (hj' : j ≤ 2*eps*N) (hn : (1-eps)*m ≤ n) :
    (1-3*eps)*N ≤ n := by
  rw [hm] at hn
  linarith [mul_nonneg he hj]

theorem visible_parent (q b r shift : ℝ)
    (hp : q ≤ b/2+shift+b*r) (hs : shift+2*b*r ≤ b/2) :
    q ≤ b*(1-r) := by linarith

theorem selected_height (shown actual c b r K : ℝ)
    (hs : shown ≤ (c+1+2*b)*r) (ha : actual ≤ shown+2*b*r)
    (hk : K=c+4*b+4) (hr : 0 ≤ r) : actual ≤ K*r := by
  rw [hk]
  linarith

theorem inherited_harmonic (H L s : ℝ)
    (hh : H ≤ -L) (hl : 0 ≤ L) (hs : 0 ≤ s) :
    H-L*s ≤ -L := by linarith [mul_nonneg hl hs]

theorem translation_exponent (a d u : ℝ) (ha : a*u=1) :
    (1+a)*u*d^2/2 = (1+u)*d^2/2 := by
  rw [add_mul, one_mul, ha, add_comm u]

theorem logarithmic_matching (P lo hi : ℝ)
    (h1 : lo ≤ hi) (h2 : hi ≤ 6-2*P)
    (h3 : 3-lo/2 ≤ P) : lo=hi ∧ hi=6-2*P := by
  constructor <;> linarith

theorem positive_energy (mean radius s : ℝ)
    (hs : s*radius < mean) : 0 < mean-s*radius := by linarith

theorem retained_levels (good bad N : ℝ)
    (hg : 3*N/8-1 ≤ good) (hb : bad ≤ 4)
    (hn : 120 ≤ N) : N/3 ≤ good-bad := by linarith

theorem endpoint_count (T expected : ℝ)
    (h : T ≤ 3*expected) (he : expected ≤ 1) : T ≤ 3 := by linarith

theorem neighbor_disjoint (r s : ℝ)
    (hr : 0 < r) (hs : s ≤ r/2) : 9*s/8 < 7*r/8 := by linarith

theorem adjacent_probability (p bad good joint : ℝ)
    (hp : 0 ≤ p) (hg : p-bad ≤ good)
    (hj : p*good/3 ≤ joint) : p*(p-bad)/3 ≤ joint := by
  linarith [mul_le_mul_of_nonneg_left hg hp]

theorem no_critical_contact (p : ℝ) (hp : 0 ≤ p) (h : p*p/3 ≤ 0) :
    p = 0 := by
  by_contra hne
  have hpos : 0 < p := lt_of_le_of_ne hp (Ne.symm hne)
  linarith [mul_pos hpos hpos]

theorem perspective_tangent (x y : ℝ) :
    x^4-y^4-4*y^3*(x-y) = (x-y)^2*((x+y)^2+2*y^2) := by ring

theorem perspective_order (x y : ℝ) :
    y^4+4*y^3*(x-y) ≤ x^4 := by
  have hs : 0 ≤ (x+y)^2+2*y^2 := by linarith [sq_nonneg (x+y), sq_nonneg y]
  have hp := mul_nonneg (sq_nonneg (x-y)) hs
  rw [← perspective_tangent] at hp
  linarith

theorem strict_secant (b c q r : ℝ)
    (hb : 0 < b) (hc : b < c) (hq : 3 < q)
    (h : c*(q-3) ≤ b*(r-3)) : q < r := by
  apply lt_of_mul_lt_mul_left _ (le_of_lt hb)
  linarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hq)]

theorem quantitative_secant (b c q r : ℝ)
    (hb : 0 < b) (h : c*(q-3) ≤ b*(r-3)) :
    (c/b-1)*(q-3) ≤ r-q := by
  apply le_of_mul_le_mul_right _ hb
  rw [mul_right_comm, sub_mul, div_mul_cancel₀ _ (ne_of_gt hb)]
  linarith

theorem cylinder_laplacian (z first second : ℝ) :
    (second+first+z/4)+(first+z/2) = second+2*first+3*z/4 := by ring

theorem remainder_factor (z b : ℝ) :
    3*z^4-4*b*z^3+b^4 = (z-b)^2*(3*z^2+2*b*z+b^2) := by ring

theorem remainder_gap (z b D : ℝ)
    (hz : 0 ≤ z) (hb : 0 ≤ b)
    (hd : 4*z^3*D=3*z^4-4*b*z^3+b^4) :
    3*z^2*(z-b)^2 ≤ 4*z^3*D := by
  rw [hd, remainder_factor]
  have h : 0 ≤ 2*b*z+b^2 := by linarith [mul_nonneg hb hz, sq_nonneg b]
  linarith [mul_nonneg (sq_nonneg (z-b)) h]

theorem translated_density (x d : ℝ) :
    ((x+d)^2-x^2)/2 = d*x+d^2/2 := by ring

theorem tilt_cost (pair integral square volume beta D err : ℝ)
    (hb : 0 ≤ beta)
    (hp : pair ≤ -beta*integral-D+err)
    (hs : square ≤ integral) (hv : volume ≤ integral) :
    beta*pair+beta^2*square/2 ≤ -beta^2*volume/2-beta*D+beta*err := by
  linarith [mul_le_mul_of_nonneg_left hp hb,
    mul_le_mul_of_nonneg_left hs (sq_nonneg beta),
    mul_le_mul_of_nonneg_left hv (sq_nonneg beta)]

theorem green_mode (v k : ℝ) (hk : v^2=1+k) :
    -(-1+v)^2-2*(-1+v)+k = 0 ∧
    -(-1-v)^2-2*(-1-v)+k = 0 := by
  constructor <;> linarith

theorem green_jump (v : ℝ) (hv : 0 < v) :
    ((-1-v)-(-1+v))/(2*v) = -1 := by
  apply (div_eq_iff (ne_of_gt (by linarith : 0 < 2*v))).mpr
  ring

theorem cap_height (b m d : ℝ)
    (h : m+2*d ≤ b/2) : b+m+2*d ≤ 2*(3*b/4) := by linarith

theorem bounded_extra_cost (b correction k : ℝ) (h : b*correction=k) :
    (b+correction)^2-b^2 = 2*k+correction^2 := by linarith

theorem critical_intensity (pi2a threshold gap : ℝ)
    (h : 6=threshold+gap) (hg : 0 < gap) (ht : 64*pi2a=threshold^2)
    (hs : 0 ≤ threshold) : pi2a < 9/16 := by
  have ht' : 0 < 6-threshold := by linarith
  have hp : 0 < 6+threshold := by linarith
  linarith [mul_pos ht' hp]

end CriticalThreshold

#print axioms CriticalThreshold.association_step
#print axioms CriticalThreshold.root_factor
#print axioms CriticalThreshold.boundary_exponent
#print axioms CriticalThreshold.unit_count
#print axioms CriticalThreshold.low_barrier
#print axioms CriticalThreshold.local_submean
#print axioms CriticalThreshold.supersolution_parent
#print axioms CriticalThreshold.rare_success
#print axioms CriticalThreshold.selected_depth
#print axioms CriticalThreshold.visible_parent
#print axioms CriticalThreshold.selected_height
#print axioms CriticalThreshold.inherited_harmonic
#print axioms CriticalThreshold.translation_exponent
#print axioms CriticalThreshold.logarithmic_matching
#print axioms CriticalThreshold.positive_energy
#print axioms CriticalThreshold.retained_levels
#print axioms CriticalThreshold.endpoint_count
#print axioms CriticalThreshold.neighbor_disjoint
#print axioms CriticalThreshold.adjacent_probability
#print axioms CriticalThreshold.no_critical_contact
#print axioms CriticalThreshold.perspective_tangent
#print axioms CriticalThreshold.perspective_order
#print axioms CriticalThreshold.strict_secant
#print axioms CriticalThreshold.quantitative_secant
#print axioms CriticalThreshold.cylinder_laplacian
#print axioms CriticalThreshold.remainder_factor
#print axioms CriticalThreshold.remainder_gap
#print axioms CriticalThreshold.translated_density
#print axioms CriticalThreshold.tilt_cost
#print axioms CriticalThreshold.green_mode
#print axioms CriticalThreshold.green_jump
#print axioms CriticalThreshold.cap_height
#print axioms CriticalThreshold.bounded_extra_cost
#print axioms CriticalThreshold.critical_intensity
