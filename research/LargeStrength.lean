import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Selected algebraic steps of Large-Strength.tex. The scale estimates, particle
   inputs and the use of the potential compactness theorem remain analytic. -/
namespace LargeStrength

theorem difference_rates (a b a' b' : ℝ) :
    a*b-a'*b' = (b+b')/2*(a-a')+(a+a')/2*(b-b') := by
  ring

theorem scalar_product (K A B : ℝ) :
    (K*A-B-(A-B))*(K*A-B-K*(A-B)) = (K-1)^2*(A*B) := by
  ring

theorem opposite_flux {A B : ℝ} (K : ℝ) (h : A*B ≤ 0) :
    (K*A-B-(A-B))*(K*A-B-K*(A-B)) ≤ 0 := by
  rw [scalar_product]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h

theorem nearest_endpoint (A B : ℝ) {K : ℝ} (hk : 1 ≤ K) :
    min |K*A-B-(A-B)| |K*A-B-K*(A-B)| = (K-1)*min |A| |B| := by
  rw [show K*A-B-(A-B) = (K-1)*A by ring,
      show K*A-B-K*(A-B) = (K-1)*B by ring,
      abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hk)]
  rcases le_total |A| |B| with h|h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hk))]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hk))]

theorem sign_loss {c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (A B : ℝ) :
    (c+e)*min |A| |B| ≤ e*|A|+c*|B| := by
  linarith only [mul_le_mul_of_nonneg_left (min_le_left |A| |B|) he,
    mul_le_mul_of_nonneg_left (min_le_right |A| |B|) hc]

theorem overlap_identity (A B : ℝ) :
    |A|+|B| = |A-B| + 2*(if A*B>0 then min |A| |B| else 0) := by
  have pos : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |a|+|b| = |a-b|+2*min |a| |b| := by
    intro a b ha hb
    rw [abs_of_nonneg ha, abs_of_nonneg hb]
    rcases le_total a b with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  split
  · next h =>
      rcases (mul_pos_iff.mp h) with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact pos _ _ ha.le hb.le
      · have h' := pos (-A) (-B) (by linarith) (by linarith)
        rw [show -A- -B = -(A-B) by ring, abs_neg, abs_neg, abs_neg] at h'
        exact h'
  · next h =>
      rcases le_total 0 A with ha|ha <;> rcases le_total 0 B with hb|hb
      · by_cases az : A = 0
        · simp [az]
        have bz : B = 0 := by
          by_contra bne
          exact h (mul_pos (lt_of_le_of_ne ha (Ne.symm az))
            (lt_of_le_of_ne hb (Ne.symm bne)))
        simp [bz]
      · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg (by linarith : 0 ≤ A-B)]
        ring
      · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (by linarith : A-B ≤ 0)]
        ring
      · by_cases az : A = 0
        · simp [az]
        have bz : B = 0 := by
          by_contra bne
          exact h (mul_pos_of_neg_of_neg (lt_of_le_of_ne ha az) (lt_of_le_of_ne hb bne))
        simp [bz]

theorem deficit_on_rare_set {s n Z X ε : ℝ} (hz : 0 ≤ Z) (hx : Z ≤ X)
    (hs : 0 < s) (he : 0 < ε) (hn : 0 ≤ n) :
    ε*s*Z ≤ (if n ≤ ε then ε*s*X else 0)+s*n*Z := by
  split
  · have h := mul_le_mul_of_nonneg_left hx (mul_pos he hs).le
    linarith only [h, mul_nonneg (mul_nonneg hs.le hn) hz]
  · next h =>
      linarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (not_le.mp h).le hs.le) hz]

theorem minority_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2*min a b)^2 ≤ 4*a*b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr h)]

theorem away_from_interface {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ε ≤ |a-b|) : ε*(2*min a b) ≤ 2*a*b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at he
    nlinarith only [mul_le_mul_of_nonneg_left he ha, sq_nonneg a]
  · rw [min_eq_right h]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at he
    nlinarith only [mul_le_mul_of_nonneg_left he hb, sq_nonneg b]

theorem full_rate {y : ℝ} (h : 0 ≤ y) (h' : y ≤ 1/2) :
    1/2 ≤ (1/2+y)*(1-y) := by
  nlinarith only [mul_nonneg h (sub_nonneg.mpr h')]

theorem secant_interval {K g : ℝ} (hk : 1 ≤ K) (hl : -1 ≤ g) (hu : g ≤ 1) :
    1 ≤ (K+1)/2 + (K-1)/2*g ∧ (K+1)/2 + (K-1)/2*g ≤ K := by
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ g+1 by linarith)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hu)]

theorem secant_flux (K A B : ℝ) :
    K*A-B = (K+1)/2*(A-B)+(K-1)/2*(A+B) := by ring

theorem secant_difference (D r g h P Q E E' : ℝ) :
    D*((1+r*g)*P+r*E) - D*((1+r*h)*Q+r*E') =
    D*((1+r*g)*(P-Q)+r*((g-h)*Q+E-E')) := by ring

theorem contradiction_at_one_scale {B Z P X : ℝ} (hb : 0 < B) (hx : B/2 ≤ X)
    (h : X ≤ P+2*Z) (hz : Z ≤ B/16) (hp : P ≤ B/4) : False := by
  linarith only [hb, hx, h, hz, hp]

theorem threshold_separation {B H P : ℝ} (hb : 0 < B)
    (defB : B = H+P) (lh : 3*H ≤ B) : B/2 < P := by
  linarith only [hb, defB, lh]

#print axioms difference_rates
#print axioms scalar_product
#print axioms opposite_flux
#print axioms nearest_endpoint
#print axioms sign_loss
#print axioms overlap_identity
#print axioms deficit_on_rare_set
#print axioms minority_square
#print axioms away_from_interface
#print axioms full_rate
#print axioms secant_interval
#print axioms secant_flux
#print axioms secant_difference
#print axioms contradiction_at_one_scale
#print axioms threshold_separation

end LargeStrength
