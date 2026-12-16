import Mathlib

/- Experiment 057: candidate coefficient interfaces. These lemmas do not establish
the coefficient isolation premises or the universal classification. -/
namespace HackingMath.CoefficientBridge

section Coefficients
variable {I E K : Type*} [DecidableEq I] [DecidableEq E] [AddCommMonoid K]

def coeffAt (s : Finset I) (exponent : I → E) (weight : I → K) (target : E) : K :=
  ∑ p ∈ s.filter (fun p => exponent p = target), weight p

theorem coeff_empty (s : Finset I) (exponent : I → E) (weight : I → K)
    (target : E) (h : ∀ p ∈ s, exponent p ≠ target) :
    coeffAt s exponent weight target = 0 := by
  have he : s.filter (fun p => exponent p = target) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun hp => h p hp.1 hp.2
  simp [coeffAt, he]

theorem coeff_single (s : Finset I) (exponent : I → E) (weight : I → K)
    (target : E) (p : I)
    (h : ∀ q, q ∈ s ∧ exponent q = target ↔ q = p) :
    coeffAt s exponent weight target = weight p := by
  have he : s.filter (fun q => exponent q = target) = {p} := by
    ext q
    simpa only [Finset.mem_filter, Finset.mem_singleton] using h q
  simp [coeffAt, he]

theorem coeff_pair (s : Finset I) (exponent : I → E) (weight : I → K)
    (target : E) (p q : I) (hpq : p ≠ q)
    (h : ∀ r, r ∈ s ∧ exponent r = target ↔ r = p ∨ r = q) :
    coeffAt s exponent weight target = weight p + weight q := by
  have he : s.filter (fun r => exponent r = target) = {p, q} := by
    ext r
    simpa only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] using h r
  simp [coeffAt, he, hpq]
end Coefficients

section Elimination
variable {K : Type*} [Field K]

theorem high_gap_zero (k c : K) (m : ℕ) (hk : k ≠ 0)
    (h : k^m * c = 0) : c = 0 := by
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hk)

theorem midpoint_relative_trace_zero (k c : K) (s m : ℕ) (hk : k ≠ 0)
    (h : k^m * (c + c^(2^s)) = 0) : c + c^(2^s) = 0 := by
  exact high_gap_zero k (c + c^(2^s)) m hk h

theorem gap_two_zero (k c A : K) (hk : k ≠ 0)
    (hA : A^2 = c*k) (h46 : A^2*k^16 = 0) : c = 0 := by
  rw [hA] at h46
  have hck : c*k = 0 := (mul_eq_zero.mp h46).resolve_right (pow_ne_zero _ hk)
  exact (mul_eq_zero.mp hck).resolve_right hk

theorem gap_three_values (k c : K) (hk : k ≠ 0)
    (h : c*k = (c*k^2)^2) : c = 0 ∨ c = (k⁻¹)^3 := by
  by_cases hc : c = 0
  · exact Or.inl hc
  · right
    have hf : c*k*(1-c*k^3) = 0 := by linear_combination h
    have hz : 1-c*k^3 = 0 :=
      (mul_eq_zero.mp hf).resolve_left (mul_ne_zero hc hk)
    have he : (1 : K) = c*k^3 := sub_eq_zero.mp hz
    calc
      c = (c*k^3)*(k⁻¹)^3 := by field_simp [hk] <;> ring
      _ = (k⁻¹)^3 := by rw [← he, one_mul]
end Elimination
end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.coeff_empty
#print axioms HackingMath.CoefficientBridge.coeff_single
#print axioms HackingMath.CoefficientBridge.coeff_pair
#print axioms HackingMath.CoefficientBridge.high_gap_zero
#print axioms HackingMath.CoefficientBridge.midpoint_relative_trace_zero
#print axioms HackingMath.CoefficientBridge.gap_two_zero
#print axioms HackingMath.CoefficientBridge.gap_three_values
