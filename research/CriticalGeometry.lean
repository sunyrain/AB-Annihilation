import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar implications used in Critical-Geometry.tex.
   These do not establish the stochastic estimates or measure statements. -/
namespace CriticalGeometry

theorem heat_sides (u p f noise mass : ℝ)
    (h : p-u=f-noise-mass) : p+mass=u-noise+f := by linarith

theorem two_positive_bounds (p b h z f : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (he : p+b=h+z+f) :
    p ≤ h+z+f ∧ b ≤ h+z+f := by
  constructor <;> linarith

theorem good_frequency (n total bad1 bad2 : ℝ) (hn : 0 ≤ n)
    (ht : 3*n/4 ≤ total) (h1 : 16*bad1 ≤ n) (h2 : 16*bad2 ≤ n) :
    n/2 ≤ total-bad1-bad2 := by linarith

theorem chains (j m : ℝ) (hj : 0 ≤ j) (hm : 0 ≤ m) :
    1+j+m ≤ (1+j)*(1+m) := by linarith [mul_nonneg hj hm]

theorem low_fraction (fraction cap threshold intensity : ℝ)
    (ha : 0 < intensity)
    (hf : intensity*fraction ≤ cap*threshold)
    (hb : 4*cap*threshold ≤ intensity) :
    fraction ≤ 1/4 := by
  apply le_of_mul_le_mul_left _ ha
  linarith

theorem high_volume (low high total : ℝ) (hl : low ≤ total/4)
    (hh : (total-high)/2 ≤ low) : total/2 ≤ high := by linarith

theorem lift_child (u p mass noise f t : ℝ)
    (he : p+mass=u+noise+f) (hm : 0 ≤ mass)
    (hp : 4*t ≤ p) (hn : noise+f ≤ 2*t) : 2*t ≤ u := by
  linarith

theorem strict_separation (u child finalHeight : ℝ)
    (hc : 0 < child) (hu : 2*child ≤ u) (hf : finalHeight ≤ child) :
    finalHeight < u := by linarith

theorem cube_power :
    3*4-3*((7:ℝ)/2)=3/2 ∧ (7:ℝ)/2-3=1/2 := by
  constructor <;> ring

theorem jensen_mass (a vol avg mass : ℝ)
    (h : a*vol^4 ≤ mass*avg^3) (hm : 0 ≤ mass)
    (V cap : ℝ) (hv : V ≤ a*vol^4) (hc : avg^3 ≤ cap) :
    V ≤ mass*cap := by linarith [mul_le_mul_of_nonneg_left hc hm]

theorem definite_loss (cap mass high rate scale : ℝ)
    (ht : 0 ≤ rate) (hm : mass ≤ cap*scale)
    (hh : rate*cap*scale ≤ high) :
    rate*mass ≤ high := by
  linarith [mul_le_mul_of_nonneg_left hm ht]

theorem descend (parent kept lost rate : ℝ)
    (ht : rate*parent ≤ lost) (hb : kept+lost ≤ parent) :
    kept ≤ (1-rate)*parent := by linarith

theorem weighted_descent (parent kept rate old next : ℝ)
    (hb : kept ≤ (1-rate)*parent) (hw : 0 ≤ next)
    (he : next*(1-rate)=old) : next*kept ≤ old*parent := by
  calc
    _ ≤ next*((1-rate)*parent) := mul_le_mul_of_nonneg_left hb hw
    _ = old*parent := by rw [← mul_assoc, he]

theorem available_ancestors (n m g : ℝ) (hn : 6*m ≤ n)
    (hg : n/2-m ≤ g) : n/3 ≤ g := by linarith

theorem some_residue (n m total largest : ℝ)
    (ht : n/3 ≤ total) (hm : total ≤ m*largest) :
    n ≤ 3*m*largest := by linarith

theorem low_exponents (gap : ℝ) (hg : 0 < gap) :
    3/2+gap=(3+2*gap)/2 ∧ gap/2-gap<0 := by
  constructor <;> linarith

theorem inverse_chain (left right productMass a : ℝ)
    (h : a*(left-right) = 3*a*productMass) (ha : 0 < a) :
    left-right = 3*productMass := by
  apply mul_left_cancel₀ (ne_of_gt ha)
  linarith

theorem absorption_mean (A a f : ℝ) (h : 3*a*f = (3/4)*(A/4)) :
    a*f = A/16 := by linarith

theorem logarithmic_weight (b q : ℝ) :
    q/4+3*b/4-b = -(b-q)/4 := by ring

theorem scaled_minimum_factor (y z : ℝ) :
    3*y^4-4*z*y^3+z^4=(y-z)^2*(3*y^2+2*y*z+z^2) := by ring

theorem scaled_minimum (y z : ℝ) :
    4*z*y^3 ≤ 3*y^4+z^4 := by
  have ht : 0 ≤ 3*y^2+2*y*z+z^2 := by
    nlinarith [sq_nonneg (y+z), sq_nonneg y]
  linarith [scaled_minimum_factor y z, mul_nonneg (sq_nonneg (y-z)) ht]

theorem power_level (a z : ℝ) (h : z^4=12*a) :
    ((4:ℝ)/3*z)^4 = (1024/27)*a := by linarith

theorem strict_threshold (a c b : ℝ) (h : b^4=(1024/27)*a)
    (ht : (243/1024)*c^2<a) : 9*c^2<b^4 := by linarith

theorem spatial_count (b c q : ℝ) (hc : 0 < c)
    (hq : q*c=2*b^2) (ht : 6<q) :
    3*c/2-b^2/2<0 := by
  linarith [mul_lt_mul_of_pos_right ht hc]

end CriticalGeometry
#print axioms CriticalGeometry.heat_sides
#print axioms CriticalGeometry.two_positive_bounds
#print axioms CriticalGeometry.good_frequency
#print axioms CriticalGeometry.chains
#print axioms CriticalGeometry.low_fraction
#print axioms CriticalGeometry.high_volume
#print axioms CriticalGeometry.lift_child
#print axioms CriticalGeometry.strict_separation
#print axioms CriticalGeometry.cube_power
#print axioms CriticalGeometry.jensen_mass
#print axioms CriticalGeometry.definite_loss
#print axioms CriticalGeometry.descend
#print axioms CriticalGeometry.weighted_descent
#print axioms CriticalGeometry.available_ancestors
#print axioms CriticalGeometry.some_residue
#print axioms CriticalGeometry.low_exponents
#print axioms CriticalGeometry.inverse_chain
#print axioms CriticalGeometry.absorption_mean
#print axioms CriticalGeometry.logarithmic_weight
#print axioms CriticalGeometry.scaled_minimum_factor
#print axioms CriticalGeometry.scaled_minimum
#print axioms CriticalGeometry.power_level
#print axioms CriticalGeometry.strict_threshold
#print axioms CriticalGeometry.spatial_count
