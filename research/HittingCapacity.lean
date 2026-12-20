import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar estimates for Hitting-Capacity.tex. Comparison, Gaussian
   integration, the tree construction and limits are separate arguments. -/
namespace HittingCapacity

theorem centered_test (logp logmass logroot depth : ℝ)
    (hd : 0 < depth) (hp : logroot+depth*logmass ≤ logp) :
    logmass ≤ (logp-logroot)/depth := by
  apply (le_div_iff₀ hd).mpr
  linarith

theorem inner_scaling (a b r : ℝ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    b+r^3*a ≤ b+r*a := by
  have hr2 : r*r ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right hr' hr]
  have hr3 := mul_le_mul_of_nonneg_right hr2 hr
  linarith [mul_le_mul_of_nonneg_right hr3 ha]

theorem first_weight (a b : ℝ) :
    2*(a+b/4)^2 ≤ 4*a^2+b^2/4 := by
  linarith [sq_nonneg (a-b/4)]

theorem tail_absorption (h main envelope term e : ℝ)
    (hh : h ≤ main+e*term)
    (ht : e*term ≤ envelope/2) (hl : main ≤ envelope/2) :
    h ≤ envelope := by linarith

theorem square_transfer (u z eta v : ℝ)
    (h : eta*v=u^2) : 2*eta*u*z ≤ eta^2*z^2+eta*v := by
  linarith [sq_nonneg (eta*z-u)]

theorem small_radius (lam cost r j : ℝ)
    (h : cost*r^3 ≤ lam/4) (hl : 0 ≤ lam) :
    -lam*(j-1)^2+cost*r^3*j^2 ≤ -lam*j^2/4+lam := by
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg j),
    mul_nonneg hl (sq_nonneg (j-2))]

theorem replacement_height (x u r z m : ℝ)
    (hr : 0 ≤ r) (hz : z ≤ m) (hx : x ≤ u+2*r*z) :
    x ≤ u+2*r*m := by
  linarith [mul_le_mul_of_nonneg_left hz hr]

theorem shifted_density (x l : ℝ) :
    (x^2-(x-l)^2)/2 = l*x-l^2/2 := by ring

theorem restoring_height (old raised actual M f : ℝ)
    (ho : old ≤ M*f) (hr : raised ≤ old+2*f)
    (ha : actual ≤ raised+2*f) :
    actual ≤ (M+4)*f := by linarith

theorem upper_envelope (T C h : ℝ)
    (hT : T ≤ C*h+T/2) : T ≤ 2*C*h := by linarith

theorem large_argument (g T S b t c : ℝ)
    (hg : g ≤ b*t*T) (ht : t ≤ c*S)
    (hb : 0 ≤ b) (hT : 0 ≤ T) :
    g ≤ b*c*S*T := by
  linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht hb) hT]

theorem recover_probability (T target small large_ : ℝ)
    (ht : target ≤ T) (hp : 0 < target)
    (he : T ≤ max small large_) (hl : large_ ≤ target/2) :
    target ≤ small := by
  rcases le_max_iff.mp (le_trans ht he) with h | h
  · exact h
  · linarith

theorem disjoint_intervals (rho : ℝ) (hr : 0 < rho) :
    4*(rho/64) < rho/8 := by linarith

theorem cluster_transitive (x y z rho : ℝ)
    (hx : x < rho/8) (hy : y < rho/8)
    (hz : z ≤ x+y) (hr : 0 ≤ rho)
    (hg : z < rho/8 ∨ 4*rho < z) : z < rho/8 := by
  rcases hg with h | h
  · exact h
  · linarith

theorem local_weight (o i : ℝ) :
    5/4*(o+i)^2 ≤ 5*o^2+5/3*i^2 := by
  linarith [sq_nonneg (3*o-i)]

theorem one_child_discount (total localTerm child error : ℝ)
    (he : 0 ≤ error) (hc : child ≤ total)
    (ht : total ≤ localTerm+error*child) :
    total*(1-error) ≤ localTerm := by
  linarith [mul_le_mul_of_nonneg_left hc he]

theorem reverse_transfer (p weight localTerm cost : ℝ)
    (hp : p ≤ weight) (hw : weight ≤ localTerm+cost)
    (hc : cost ≤ p/2) : p/2 ≤ localTerm := by linarith

theorem overlap_count (n : ℝ) (hl : 1 ≤ n) (hu : n ≤ 8) :
    n*(n-1)/2 ≤ 4*(n-1) := by
  linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

theorem child_energy_identity (mass a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    mass^2/a-mass^2/b = (mass^2*(b-a))/(a*b) := by
  apply (eq_div_iff (ne_of_gt (mul_pos ha hb))).mpr
  rw [sub_mul, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt ha)]
  rw [mul_comm a b, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hb)]
  ring

theorem pair_sum_identity (a b c : ℝ) :
    (a+b+c)^2-(a^2+b^2+c^2)=2*(a*b+a*c+b*c) := by ring

theorem flow_deficit (mass pq sum c r t deficit : ℝ)
    (hp : 0 < pq) (hs : pq ≤ sum)
    (h : c*r*sum^2*(1-t) ≤ sum-pq)
    (hr : 0 ≤ c*r*(1-t))
    (he : deficit*(pq*sum)=mass^2*(sum-pq)) :
    c*mass^2*r*(1-t) ≤ deficit := by
  have hs' := lt_of_lt_of_le hp hs
  have hx := mul_le_mul_of_nonneg_right hs (le_of_lt hs')
  have hy := mul_le_mul_of_nonneg_left hx hr
  have hz : c*r*(1-t)*(pq*sum) ≤ sum-pq := by linarith
  apply le_of_mul_le_mul_right _ (mul_pos hp hs')
  rw [he]
  linarith [mul_le_mul_of_nonneg_left hz (sq_nonneg mass)]

theorem split_weight (parent left right : ℝ)
    (he : left+right=1) :
    parent*(1-(left^2+right^2)) = 2*parent*left*right := by
  have h := congrArg (fun x : ℝ => parent*x^2) he
  dsimp at h
  linarith

theorem level_balance (node child ratio t : ℝ)
    (h : ratio*child=node*t) :
    node*(1-t)=node-ratio*child := by linarith

theorem telescoping (total roots leaves ratio cost : ℝ)
    (h : total-leaves-ratio*(total-roots) ≤ cost)
    (hr : 0 ≤ ratio) (hb : 0 ≤ roots) :
    (1-ratio)*total ≤ cost+leaves := by
  linarith [mul_nonneg hr hb]

theorem root_normalization (p s : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1) (hs : p ≤ s) :
    1+1/s ≤ 2/p := by
  have h1 : 1/s ≤ 1/p := one_div_le_one_div_of_le hp hs
  have h2 : 1 ≤ 1/p := (le_div_iff₀ hp).mpr (by linarith)
  calc
    1+1/s ≤ 1/p+1/p := add_le_add h2 h1
    _ = 2/p := by ring

theorem neighbor_energy (x y : ℝ) :
    2*x*y ≤ x^2+y^2 := by linarith [sq_nonneg (x-y)]

theorem positive_capacity (p energy lower moment : ℝ)
    (hc : lower^2 ≤ p*moment) (he : moment ≤ energy)
    (hp : 0 ≤ p) (hd : 0 < energy) :
    lower^2/energy ≤ p := by
  apply (div_le_iff₀ hd).mpr
  linarith [mul_le_mul_of_nonneg_left he hp]

theorem dyadic_doubling (d tiny large : ℝ)
    (h : tiny ≤ d) (hl : large ≤ 2*d) :
    max tiny large ≤ 2*d ∨ d < 0 := by
  by_cases hd : d < 0
  · exact Or.inr hd
  · exact Or.inl (max_le (by linarith) hl)

theorem finite_density (cost cutoff mass : ℝ)
    (hm : 0 ≤ mass) (hc : cost < cutoff)
    (h : cutoff*mass ≤ cost*mass) : mass=0 := by
  by_contra hne
  have hp : 0 < mass := lt_of_le_of_ne hm (Ne.symm hne)
  linarith [mul_lt_mul_of_pos_right hc hp]

theorem mass_zero (p m : ℝ)
    (hp : 0 < p) (hm : 0 ≤ m) (h : p*m/3 ≤ 0) : m=0 := by
  by_contra hne
  have hpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hne)
  linarith [mul_pos hp hpos]

theorem dimension_power (m a d : ℝ) (hd : d=3-a) :
    3*m-(m-1)*a=3+(m-1)*d := by rw [hd]; ring

theorem conditional_moment (joint hit scale m : ℝ)
    (hh : 0 < hit) (hj : joint ≤ m*scale*hit) :
    joint/hit ≤ m*scale := (div_le_iff₀ hh).mpr hj

theorem endpoint_lower (moment integral prefactor logHeight : ℝ)
    (hm : prefactor ≤ moment) (hi : integral ≤ moment)
    (hl : prefactor*logHeight ≤ integral) :
    prefactor*(1+logHeight)/2 ≤ moment := by linarith

end HittingCapacity

#print axioms HittingCapacity.centered_test
#print axioms HittingCapacity.inner_scaling
#print axioms HittingCapacity.first_weight
#print axioms HittingCapacity.tail_absorption
#print axioms HittingCapacity.square_transfer
#print axioms HittingCapacity.small_radius
#print axioms HittingCapacity.replacement_height
#print axioms HittingCapacity.shifted_density
#print axioms HittingCapacity.restoring_height
#print axioms HittingCapacity.upper_envelope
#print axioms HittingCapacity.large_argument
#print axioms HittingCapacity.recover_probability
#print axioms HittingCapacity.disjoint_intervals
#print axioms HittingCapacity.cluster_transitive
#print axioms HittingCapacity.local_weight
#print axioms HittingCapacity.one_child_discount
#print axioms HittingCapacity.reverse_transfer
#print axioms HittingCapacity.overlap_count
#print axioms HittingCapacity.child_energy_identity
#print axioms HittingCapacity.pair_sum_identity
#print axioms HittingCapacity.flow_deficit
#print axioms HittingCapacity.split_weight
#print axioms HittingCapacity.level_balance
#print axioms HittingCapacity.telescoping
#print axioms HittingCapacity.root_normalization
#print axioms HittingCapacity.neighbor_energy
#print axioms HittingCapacity.positive_capacity
#print axioms HittingCapacity.dyadic_doubling
#print axioms HittingCapacity.finite_density
#print axioms HittingCapacity.mass_zero
#print axioms HittingCapacity.dimension_power
#print axioms HittingCapacity.conditional_moment
#print axioms HittingCapacity.endpoint_lower
