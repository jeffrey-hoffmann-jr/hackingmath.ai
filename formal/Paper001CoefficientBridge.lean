import Mathlib
import Paper001Draft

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


/- Experiment 059: cyclic carry arithmetic and uniqueness of sparse binary
representatives. The fixed Laurent index-isolation cases are still separate. -/
namespace HackingMath.CoefficientBridge

def binaryValue : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * binaryValue bs

theorem binaryValue_lt_pow (bs : List Bool) :
    binaryValue bs < 2^bs.length := by
  induction bs with
  | nil => simp [binaryValue]
  | cons b bs ih =>
    cases b <;> simp [binaryValue, pow_succ] <;> omega

theorem binaryValue_sparse (bs : List Bool) (h : false ∈ bs) :
    binaryValue bs + 1 < 2^bs.length := by
  induction bs with
  | nil => simp at h
  | cons b bs ih =>
    have hb := binaryValue_lt_pow bs
    cases b
    · simp [binaryValue, pow_succ]
      omega
    · have ht : false ∈ bs := by simpa using h
      have hs := ih ht
      simp [binaryValue, pow_succ]
      omega

theorem binaryValue_injective_length (xs ys : List Bool)
    (hlen : xs.length = ys.length) (hv : binaryValue xs = binaryValue ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons b bs ih =>
    cases ys with
    | nil => simp at hlen
    | cons c cs =>
      have hl : bs.length = cs.length := by simpa using hlen
      cases b <;> cases c
      · have he : bs = cs := ih cs hl (by simp [binaryValue] at hv; omega)
        rw [he]
      · simp [binaryValue] at hv
        omega
      · simp [binaryValue] at hv
        omega
      · have he : bs = cs := ih cs hl (by simp [binaryValue] at hv; omega)
        rw [he]

theorem sparse_residue_unique (xs ys : List Bool) (n : ℕ)
    (hx : xs.length = n) (hy : ys.length = n)
    (hsx : false ∈ xs) (hsy : false ∈ ys)
    (h : binaryValue xs % (2^n-1) = binaryValue ys % (2^n-1)) :
    xs = ys := by
  have bx := binaryValue_sparse xs hsx
  have bys := binaryValue_sparse ys hsy
  rw [hx] at bx
  rw [hy] at bys
  rw [Nat.mod_eq_of_lt (show binaryValue xs < 2^n-1 by omega),
      Nat.mod_eq_of_lt (show binaryValue ys < 2^n-1 by omega)] at h
  exact binaryValue_injective_length xs ys (hx.trans hy.symm) h

theorem cyclic_carry (n p : ℕ) (hn : 2 ≤ n) (hp : p < n) :
    (2^p+2^p) % (2^n-1) = 2^((p+1)%n) % (2^n-1) := by
  have he : (2:ℕ)^p+2^p = 2^(p+1) := by rw [pow_succ]; omega
  rw [he]
  by_cases h : p+1<n
  · rw [Nat.mod_eq_of_lt h]
  · have hh : p+1=n := by omega
    rw [hh, Nat.mod_self, pow_zero]
    have hpos : 0 < (2:ℕ)^n := pow_pos (by decide) _
    have heq : (2:ℕ)^n = (2^n-1)+1 := by omega
    conv_lhs => arg 1; rw [heq]
    simp

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.binaryValue_lt_pow
#print axioms HackingMath.CoefficientBridge.binaryValue_sparse
#print axioms HackingMath.CoefficientBridge.binaryValue_injective_length
#print axioms HackingMath.CoefficientBridge.sparse_residue_unique
#print axioms HackingMath.CoefficientBridge.cyclic_carry


/- Experiment 060: actual modular exponent isolation for the A-term
of the -46 coefficient, not merely a conditional coefficient equation. -/
namespace HackingMath.CoefficientBridge

theorem pow2_factor (a b : ℕ) (h : a ≤ b) :
    (2:ℕ)^b = 2^a * 2^(b-a) := by
  rw [← pow_add]
  congr 1
  omega

theorem pow2_mono (a b : ℕ) (h : a ≤ b) :
    (2:ℕ)^a ≤ 2^b := by
  rw [pow2_factor a b h]
  have hp : 0 < (2:ℕ)^(b-a) := pow_pos (by decide) _
  calc
    (2:ℕ)^a = 2^a * 1 := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem low46_A_product (n l t : ℕ) (hn : 7 ≤ n)
    (hl : l < n) (ht : t < n)
    (h : (46+2^l) % (2^n-1) = (3*2^t) % (2^n-1)) :
    l = 1 ∧ t = 4 := by
  have hhalf := pow2_factor (n-1) n (by omega)
  have hquarter := pow2_factor (n-2) (n-1) (by omega)
  have he1 : n-(n-1)=1 := by omega
  have he2 : n-1-(n-2)=1 := by omega
  rw [he1] at hhalf
  rw [he2] at hquarter
  norm_num at hhalf hquarter
  have h64 := pow2_mono 6 (n-1) (by omega)
  norm_num at h64
  have hL := pow2_mono l (n-1) (by omega)
  have hbound : 46+2^l < (2:ℕ)^n-1 := by omega
  rw [Nat.mod_eq_of_lt hbound] at h
  by_cases htlast : t = n-1
  · have he : 3*2^t = (2:ℕ)^n-1 + (2^(n-1)+1) := by
      rw [htlast]
      omega
    have hb : (2:ℕ)^(n-1)+1 < 2^n-1 := by omega
    rw [he, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hb] at h
    by_cases hlzero : l=0
    · rw [hlzero, pow_zero] at h
      omega
    · have hv := pow2_factor 1 l (by omega)
      have hw := pow2_factor 1 (n-1) (by omega)
      norm_num at hv hw
      omega
  · have hT := pow2_mono t (n-2) (by omega)
    have hb : 3*2^t < (2:ℕ)^n-1 := by omega
    rw [Nat.mod_eq_of_lt hb] at h
    by_cases hlzero : l=0
    · rw [hlzero, pow_zero] at h
      by_cases htz : t=0
      · rw [htz, pow_zero] at h
        omega
      · have hv := pow2_factor 1 t (by omega)
        norm_num at hv
        omega
    · by_cases hlone : l=1
      · refine ⟨hlone, ?_⟩
        rw [hlone] at h
        norm_num at h
        by_contra hne
        by_cases hsmall : t<4
        · have hv := pow2_mono t 3 (by omega)
          norm_num at hv
          omega
        · have hv := pow2_mono 5 t (by omega)
          norm_num at hv
          omega
      · have hv := pow2_factor 2 l (by omega)
        norm_num at hv
        by_cases hsmall : t<2
        · have hw := pow2_mono t 1 (by omega)
          norm_num at hw
          omega
        · have hw := pow2_factor 2 t (by omega)
          norm_num at hw
          omega

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.pow2_factor
#print axioms HackingMath.CoefficientBridge.pow2_mono
#print axioms HackingMath.CoefficientBridge.low46_A_product


/- Experiment 061: all -21 direct and product collisions, via a finite
residue reduction. Here s is the signed base (0,3,-3), v is 0 for
a direct term or 3 for a product term, and j is an integer witness
of congruence modulo 2^n-1. -/
namespace HackingMath.CoefficientBridge

theorem pow2_int_mono (a b : ℕ) (h : a ≤ b) :
    (2:ℤ)^a ≤ 2^b := by
  exact_mod_cast pow2_mono a b h

theorem pow2_mod128_zero (e : ℕ) (he : 7 ≤ e) :
    (2:ℤ)^e % 128 = 0 := by
  have hf : (2:ℤ)^e = 2^7 * 2^(e-7) := by
    rw [← pow_add]
    congr 1
    omega
  norm_num at hf
  rw [hf]
  omega

theorem pow2_residue128 (e : ℕ) :
    (e=0 ∧ (2:ℤ)^e % 128=1) ∨
    (e=1 ∧ (2:ℤ)^e % 128=2) ∨
    (e=2 ∧ (2:ℤ)^e % 128=4) ∨
    (e=3 ∧ (2:ℤ)^e % 128=8) ∨
    (e=4 ∧ (2:ℤ)^e % 128=16) ∨
    (e=5 ∧ (2:ℤ)^e % 128=32) ∨
    (e=6 ∧ (2:ℤ)^e % 128=64) ∨
    (7 ≤ e ∧ (2:ℤ)^e % 128=0) := by
  by_cases he : e < 7
  · interval_cases e <;> norm_num
  · have hg : 7 ≤ e := by omega
    have hz := pow2_mod128_zero e hg
    omega

set_option maxHeartbeats 8000000 in
theorem low21_all_collisions (n l t : ℕ) (s v j : ℤ)
    (hn : 7 ≤ n) (hl : l < n) (ht : t < n)
    (hs : s=0 ∨ s=3 ∨ s = -3) (hv : v=0 ∨ v=3)
    (h : 21+s*(2:ℤ)^l-v*2^t = j*(2^n-1)) :
    s=3 ∧ v=3 ∧ l=0 ∧ t=3 ∧ j=0 := by
  have hhalf : (2:ℤ)^n = 2*(2:ℤ)^(n-1) := by
    have he : n = n-1+1 := by omega
    conv_lhs => rw [he]
    rw [pow_succ]
    ring
  have hH := pow2_int_mono 6 (n-1) (by omega)
  norm_num at hH
  have hL := pow2_int_mono l (n-1) (by omega)
  have hT := pow2_int_mono t (n-1) (by omega)
  have hLp : (0:ℤ) < 2^l := pow_pos (by decide) _
  have hTp : (0:ℤ) < 2^t := pow_pos (by decide) _
  have hM : (0:ℤ) ≤ 2^n-1 := by omega
  have hb : 21-6*(2:ℤ)^(n-1) ≤ 21+s*2^l-v*2^t ∧
      21+s*2^l-v*2^t ≤ 21+3*(2:ℤ)^(n-1) := by
    rcases hs with rfl | rfl | rfl <;>
      rcases hv with rfl | rfl <;> omega
  have hj : -2 ≤ j ∧ j ≤ 1 := by
    constructor
    · by_contra hn'
      have hm := mul_le_mul_of_nonneg_right (show j ≤ -3 by omega) hM
      rw [← h] at hm
      omega
    · by_contra hn'
      have hm := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ j by omega) hM
      rw [← h] at hm
      omega
  have hnr := pow2_mod128_zero n hn
  have hlr := pow2_residue128 l
  have htr := pow2_residue128 t
  have hj' : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 := by omega
  rcases hs with rfl | rfl | rfl <;>
    rcases hv with rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl <;> omega

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.pow2_int_mono
#print axioms HackingMath.CoefficientBridge.pow2_mod128_zero
#print axioms HackingMath.CoefficientBridge.pow2_residue128
#print axioms HackingMath.CoefficientBridge.low21_all_collisions

/- Experiment 061: all -46 collisions, including exclusion of direct terms. -/
namespace HackingMath.CoefficientBridge

/- Small, kernel-checked finite table. Split the signed coefficients before
   decide, so each closed proposition has just 8*8 cases. No native_decide. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem low46_finite_table (s v j : ℤ)
    (hs : s=0 ∨ s=1 ∨ s = -1 ∨ s=3 ∨ s = -3)
    (hv : v=0 ∨ v=3)
    (hj : j = -2 ∨ j = -1 ∨ j=0 ∨ j=1) :
    ∀ a b : Fin 8,
      (46+s*((2:ℤ)^a.val % 128)-v*((2:ℤ)^b.val % 128)+j)%128=0 →
      (s=1 ∧ v=3 ∧ j = -2 ∧ a.val=2 ∧ b.val=4) ∨
      (s=1 ∧ v=3 ∧ j=0 ∧ a.val=1 ∧ b.val=4) ∨
      (s=1 ∧ v=3 ∧ j=1 ∧ a.val=0 ∧ b.val=4) ∨
      (s = -1 ∧ v=3 ∧ j = -2 ∧ a.val=5 ∧ b.val=2) ∨
      (s=3 ∧ v=3 ∧ j = -2 ∧ a.val=5 ∧ b.val=2) ∨
      (s=3 ∧ v=3 ∧ j = -1 ∧ a.val=0 ∧ b.val=4) := by
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;> decide

theorem pow2_mod128_cap (e : ℕ) :
    (2:ℤ)^e %128 = 2^(min e 7)%128 := by
  by_cases h : e ≤ 7
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (show 7 ≤ e by omega), pow2_mod128_zero e (by omega)]
    norm_num

set_option maxHeartbeats 8000000 in
theorem low46_all_collisions (n l t : ℕ) (s v j : ℤ)
    (hn : 7 ≤ n) (hl : l < n) (ht : t < n)
    (hs : s=0 ∨ s=1 ∨ s = -1 ∨ s=3 ∨ s = -3) (hv : v=0 ∨ v=3)
    (h : 46+s*(2:ℤ)^l-v*2^t = j*(2^n-1)) :
    s=1 ∧ v=3 ∧ l=1 ∧ t=4 ∧ j=0 := by
  have hhalf : (2:ℤ)^n = 2*(2:ℤ)^(n-1) := by
    have he : n = n-1+1 := by omega
    conv_lhs => rw [he]
    rw [pow_succ]
    ring
  have hH := pow2_int_mono 6 (n-1) (by omega)
  norm_num at hH
  have hL := pow2_int_mono l (n-1) (by omega)
  have hT := pow2_int_mono t (n-1) (by omega)
  have hLp : (0:ℤ) < 2^l := pow_pos (by decide) _
  have hTp : (0:ℤ) < 2^t := pow_pos (by decide) _
  have hM : (0:ℤ) ≤ 2^n-1 := by omega
  have hb : 46-6*(2:ℤ)^(n-1) ≤ 46+s*2^l-v*2^t ∧
      46+s*2^l-v*2^t ≤ 46+3*(2:ℤ)^(n-1) := by
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl <;> omega
  have hj : -2 ≤ j ∧ j ≤ 1 := by
    constructor
    · by_contra hn'
      have hm := mul_le_mul_of_nonneg_right (show j ≤ -3 by omega) hM
      rw [← h] at hm
      omega
    · by_contra hn'
      have hm := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ j by omega) hM
      rw [← h] at hm
      omega
  have hnr := pow2_mod128_zero n hn
  have hj' : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 := by omega
  have hm : (46+s*((2:ℤ)^l%128)-v*((2:ℤ)^t%128)+j)%128=0 := by
    clear hhalf hH hL hT hLp hTp hM hb hj
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl <;>
      rcases hj' with rfl | rfl | rfl | rfl <;> omega
  let aa : Fin 8 := ⟨min l 7, by omega⟩
  let bb : Fin 8 := ⟨min t 7, by omega⟩
  have hm' : (46+s*((2:ℤ)^aa.val%128)-v*((2:ℤ)^bb.val%128)+j)%128=0 := by
    change (46+s*((2:ℤ)^(min l 7)%128)-v*((2:ℤ)^(min t 7)%128)+j)%128=0
    rw [← pow2_mod128_cap l, ← pow2_mod128_cap t]
    exact hm
  have hc' := low46_finite_table s v j hs hv hj' aa bb hm'
  change
      (s=1 ∧ v=3 ∧ j = -2 ∧ min l 7=2 ∧ min t 7=4) ∨
      (s=1 ∧ v=3 ∧ j=0 ∧ min l 7=1 ∧ min t 7=4) ∨
      (s=1 ∧ v=3 ∧ j=1 ∧ min l 7=0 ∧ min t 7=4) ∨
      (s = -1 ∧ v=3 ∧ j = -2 ∧ min l 7=5 ∧ min t 7=2) ∨
      (s=3 ∧ v=3 ∧ j = -2 ∧ min l 7=5 ∧ min t 7=2) ∨
      (s=3 ∧ v=3 ∧ j = -1 ∧ min l 7=0 ∧ min t 7=4) at hc'
  have hll : l ≤ 7 := by
    by_contra hh
    rw [Nat.min_eq_right (show 7 ≤ l by omega)] at hc'
    omega
  have htt : t ≤ 7 := by
    by_contra hh
    rw [Nat.min_eq_right (show 7 ≤ t by omega)] at hc'
    omega
  rw [Nat.min_eq_left hll, Nat.min_eq_left htt] at hc'
  have hc := hc'
  rcases hc with he | he | he | he | he | he
  all_goals
    rcases he with ⟨rfl,rfl,rfl,rfl,rfl⟩
    norm_num at h ⊢ <;> omega

end HackingMath.CoefficientBridge
#print axioms HackingMath.CoefficientBridge.low46_finite_table
#print axioms HackingMath.CoefficientBridge.pow2_mod128_cap
#print axioms HackingMath.CoefficientBridge.low46_all_collisions


/- Experiment 062: certify the two predicted high-gap product
contributions and the nonadjacency of the remaining two-bit direct case.
Exhaustive high-gap product exclusion is not yet proved in Lean. -/
namespace HackingMath.CoefficientBridge

theorem high_product_expected_ordinary (s : ℕ) :
    ((2:ℤ)^s+1-3*2^0)*2^0 - 3*2^(s+1) = -5*2^s-2 := by
  rw [pow_succ]
  norm_num <;> ring

theorem high_product_expected_midpoint (s : ℕ) :
    ((2:ℤ)^s+1-3*2^1)*2^s - 3*2^0 =
      (-5*2^s-2)+(2^(2*s)-1) := by
  rw [show 2*s=s+s by omega, pow_add]
  norm_num <;> ring

theorem high_direct_two_bit_nonadjacent (n s : ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) :
    (1+1)%n ≠ s+3 ∧ (s+3+1)%n ≠ 1 := by
  constructor
  · rw [Nat.mod_eq_of_lt (show 1+1<n by omega)]
    omega
  · by_cases h : s+3+1<n
    · rw [Nat.mod_eq_of_lt h]
      omega
    · have he : s+3+1=n := by omega
      rw [he, Nat.mod_self]
      decide

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.high_product_expected_ordinary
#print axioms HackingMath.CoefficientBridge.high_product_expected_midpoint
#print axioms HackingMath.CoefficientBridge.high_direct_two_bit_nonadjacent


/- Experiment 063: finish the index recovery after cyclic carry support
classification. The support classification itself remains a paper proof. -/
namespace HackingMath.CoefficientBridge

theorem sum_index_mod_cases (n a b : ℕ) (ha : a < n) (hb : b < n) :
    (a+b < n ∧ (a+b)%n = a+b) ∨
    (n ≤ a+b ∧ (a+b)%n = a+b-n) := by
  by_cases h : a+b < n
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · have hle : n ≤ a+b := by omega
    have hlt : a+b-n < n := by omega
    exact Or.inr ⟨hle, by rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt]⟩

theorem high_four_bit_indices (n s i j l p u t : ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hi : 1 ≤ i) (hi2 : 2*i ≤ n)
    (hj : j < i) (hl : l < n) (hp : p = (i+l)%n)
    (hu : u = (j+l)%n)
    (hshape :
      (((l=0 ∧ p=s) ∨ (l=s ∧ p=0)) ∧
        ((u=0 ∧ t=s+1) ∨ (u=s+1 ∧ t=0))) ∨
      (((l=2 ∧ p=s) ∨ (l=s ∧ p=2)) ∧
        ((u=1 ∧ t=s+1) ∨ (u=s+1 ∧ t=1)))) :
    (i=s ∧ j=0 ∧ l=0 ∧ t=s+1) ∨
    (n=2*s ∧ i=s ∧ j=1 ∧ l=s ∧ t=0) := by
  have hpc := sum_index_mod_cases n i l (by omega) hl
  have huc := sum_index_mod_cases n j l (by omega) hl
  rw [← hp] at hpc
  rw [← hu] at huc
  clear hp hu
  rcases hshape with ⟨hlp,hut⟩ | ⟨hlp,hut⟩ <;>
    rcases hlp with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    rcases hut with ⟨h3,h4⟩ | ⟨h3,h4⟩ <;>
    rcases hpc with ⟨h5,h6⟩ | ⟨h5,h6⟩ <;>
    rcases huc with ⟨h7,h8⟩ | ⟨h7,h8⟩ <;> omega

theorem high_two_bit_indices (n s i j l p u : ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hi : 1 ≤ i) (hi2 : 2*i ≤ n)
    (hj : j < i) (hl : l < n) (hp : p = (i+l)%n)
    (hu : u = (j+l)%n)
    (hshape : (l=s ∧ p=s+1) ∨ (l=s+1 ∧ p=s)) :
    i=1 ∧ j=0 ∧ l=s ∧ u=s := by
  have hpc := sum_index_mod_cases n i l (by omega) hl
  have huc := sum_index_mod_cases n j l (by omega) hl
  rw [← hp] at hpc
  rw [← hu] at huc
  clear hp hu
  rcases hshape with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    rcases hpc with ⟨h3,h4⟩ | ⟨h3,h4⟩ <;>
    rcases huc with ⟨h5,h6⟩ | ⟨h5,h6⟩ <;> omega

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.sum_index_mod_cases
#print axioms HackingMath.CoefficientBridge.high_four_bit_indices
#print axioms HackingMath.CoefficientBridge.high_two_bit_indices


/- Experiment 064: local cyclic carries preserve arbitrary sums, so
   normalization can be performed without changing the surrounding bits. -/
namespace HackingMath.CoefficientBridge

theorem cyclic_carry_context (n p z : ℕ) (hn : 2 ≤ n) (hp : p < n) :
    (2^p+2^p+z)%(2^n-1) = (2^((p+1)%n)+z)%(2^n-1) := by
  calc
    _ = (((2^p+2^p)%(2^n-1)) + z%(2^n-1))%(2^n-1) :=
      Nat.add_mod _ _ _
    _ = ((2^((p+1)%n)%(2^n-1)) + z%(2^n-1))%(2^n-1) := by
      rw [cyclic_carry n p hn hp]
    _ = _ := (Nat.add_mod _ _ _).symm

def bitSum (xs : List ℕ) : ℕ := (xs.map fun p => 2^p).sum

theorem cyclic_carry_list (n p : ℕ) (xs : List ℕ)
    (hn : 2 ≤ n) (hp : p < n) :
    bitSum (p::p::xs)%(2^n-1) = bitSum (((p+1)%n)::xs)%(2^n-1) := by
  simp only [bitSum, List.map_cons, List.sum_cons]
  rw [← Nat.add_assoc]
  exact cyclic_carry_context n p _ hn hp

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.cyclic_carry_context
#print axioms HackingMath.CoefficientBridge.cyclic_carry_list


/- Experiments 065–066: normalization existence and canonical support.
   These declarations are candidates until the full CI axiom audit passes. -/
namespace HackingMath.CoefficientBridge

theorem bitSum_append_065 (xs ys : List ℕ) :
    bitSum (xs ++ ys) = bitSum xs + bitSum ys := by
  simp [bitSum, List.map_append, List.sum_append]

theorem split_mem_065 (p : ℕ) (xs : List ℕ) (h : p ∈ xs) :
    ∃ pre post : List ℕ, xs = pre ++ (p :: post) := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with he | hm
    · subst x
      exact ⟨[], xs, rfl⟩
    · obtain ⟨pre, post, hp⟩ := ih hm
      exact ⟨x :: pre, post, by simp [hp]⟩

theorem split_duplicate_065 (xs : List ℕ) (h : ¬ xs.Nodup) :
    ∃ (p : ℕ) (pre mid post : List ℕ),
      xs = pre ++ (p :: (mid ++ (p :: post))) := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hm : x ∈ xs
    · obtain ⟨mid, post, he⟩ := split_mem_065 x xs hm
      exact ⟨x, [], mid, post, by simp [he]⟩
    · have hd : ¬ xs.Nodup := by
        intro hd
        exact h (List.nodup_cons.mpr ⟨hm, hd⟩)
      obtain ⟨p, pre, mid, post, he⟩ := ih hd
      exact ⟨p, x :: pre, mid, post, by simp [he]⟩

theorem carry_anywhere_065 (n p : ℕ) (pre mid post : List ℕ)
    (hn : 2 ≤ n) (hp : p < n) :
    bitSum (pre ++ (p :: (mid ++ (p :: post)))) % (2^n-1) =
      bitSum (((p+1)%n) :: (pre ++ mid ++ post)) % (2^n-1) := by
  have hleft : bitSum (pre ++ (p :: (mid ++ (p :: post)))) =
      2^p + 2^p + (bitSum pre + bitSum mid + bitSum post) := by
    simp [bitSum, List.map_append, List.sum_append] <;> ac_rfl
  have hright : bitSum (((p+1)%n) :: (pre ++ mid ++ post)) =
      2^((p+1)%n) + (bitSum pre + bitSum mid + bitSum post) := by
    simp [bitSum, List.map_append, List.sum_append] <;> ac_rfl
  rw [hleft, hright]
  exact cyclic_carry_context n p _ hn hp

theorem carry_step_065 (n : ℕ) (hn : 2 ≤ n) (xs : List ℕ)
    (hb : ∀ p ∈ xs, p < n) (hd : ¬ xs.Nodup) :
    ∃ ys : List ℕ, ys.length + 1 = xs.length ∧
      (∀ p ∈ ys, p < n) ∧
      bitSum ys % (2^n-1) = bitSum xs % (2^n-1) := by
  obtain ⟨p, pre, mid, post, he⟩ := split_duplicate_065 xs hd
  have hp : p < n := hb p (by rw [he]; simp)
  let ys := ((p+1)%n) :: (pre ++ mid ++ post)
  refine ⟨ys, ?_, ?_, ?_⟩
  · rw [he]
    simp [ys] <;> omega
  · intro q hq
    have hqn : n > 0 := by omega
    simp only [ys, List.mem_cons, List.mem_append] at hq
    rcases hq with hq | hq
    · rw [hq]
      exact Nat.mod_lt _ hqn
    · apply hb q
      rw [he]
      simp only [List.mem_append, List.mem_cons]
      aesop
  · rw [he]
    exact (carry_anywhere_065 n p pre mid post hn hp).symm

theorem normalize_exists_065 (n : ℕ) (hn : 2 ≤ n) (m : ℕ) :
    ∀ xs : List ℕ, xs.length = m → (∀ p ∈ xs, p < n) →
      ∃ ys : List ℕ, ys.Nodup ∧ ys.length ≤ xs.length ∧
        (∀ p ∈ ys, p < n) ∧
        bitSum ys % (2^n-1) = bitSum xs % (2^n-1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro xs hl hb
    by_cases hd : xs.Nodup
    · exact ⟨xs, hd, le_rfl, hb, rfl⟩
    · obtain ⟨zs, hlen, hzb, hres⟩ := carry_step_065 n hn xs hb hd
      have hlt : zs.length < m := by omega
      obtain ⟨ys, hyd, hyl, hyb, hyr⟩ := ih zs.length hlt zs rfl hzb
      exact ⟨ys, hyd, by omega, hyb, hyr.trans hres⟩

def bitSetValue (S : Finset ℕ) : ℕ := ∑ p ∈ S, 2^p

theorem bitSet_split (S : Finset ℕ) (n : ℕ) :
    bitSetValue S = bitSetValue (S.erase n) + (if n ∈ S then 2^n else 0) := by
  by_cases h : n ∈ S
  · simp only [if_pos h, bitSetValue]
    exact (Finset.sum_erase_add S (fun p : ℕ => (2:ℕ)^p) h).symm
  · simp [h, Finset.erase_eq_of_notMem h]

theorem erase_top_bounded (S : Finset ℕ) (n : ℕ) (h : S ⊆ Finset.range (n+1)) :
    S.erase n ⊆ Finset.range n := by
  intro x hx
  have hn := (Finset.mem_erase.mp hx).1
  have hb := Finset.mem_range.mp (h (Finset.mem_erase.mp hx).2)
  exact Finset.mem_range.mpr (by omega)

theorem bitSet_bound (n : ℕ) :
    ∀ S : Finset ℕ, S ⊆ Finset.range n → bitSetValue S + 1 ≤ 2^n := by
  induction n with
  | zero =>
    intro S h
    have he : S = ∅ := by
      ext x
      constructor
      · intro hx
        have hh := h hx
        simp at hh
      · intro hx
        simp at hx
    simp [he, bitSetValue]
  | succ n ih =>
    intro S h
    have hb := ih (S.erase n) (erase_top_bounded S n h)
    rw [bitSet_split S n, pow_succ]
    split <;> omega

theorem bitSet_injective (n : ℕ) :
    ∀ A B : Finset ℕ, A ⊆ Finset.range n → B ⊆ Finset.range n →
      bitSetValue A = bitSetValue B → A = B := by
  induction n with
  | zero =>
    intro A B ha hb hv
    ext x
    constructor
    · intro hx
      have hh := ha hx
      simp at hh
    · intro hx
      have hh := hb hx
      simp at hh
  | succ n ih =>
    intro A B ha hb hv
    have ha' := erase_top_bounded A n ha
    have hb' := erase_top_bounded B n hb
    have ba := bitSet_bound n (A.erase n) ha'
    have bb := bitSet_bound n (B.erase n) hb'
    have hval := hv
    rw [bitSet_split A n, bitSet_split B n] at hval
    have htop : n ∈ A ↔ n ∈ B := by
      constructor
      · intro hA
        by_contra hB
        rw [if_pos hA, if_neg hB] at hval
        omega
      · intro hB
        by_contra hA
        rw [if_neg hA, if_pos hB] at hval
        omega
    have he : A.erase n = B.erase n := by
      apply ih _ _ ha' hb'
      by_cases hA : n ∈ A
      · have hB := htop.mp hA
        rw [if_pos hA, if_pos hB] at hval
        omega
      · have hB : n ∉ B := fun h => hA (htop.mpr h)
        rw [if_neg hA, if_neg hB] at hval
        omega
    ext x
    by_cases hx : x = n
    · subst x
      exact htop
    · have hm : x ∈ A.erase n ↔ x ∈ B.erase n := by rw [he]
      simpa [Finset.mem_erase, hx] using hm

theorem bitSet_full (n : ℕ) : bitSetValue (Finset.range n) + 1 = 2^n := by
  induction n with
  | zero => simp [bitSetValue]
  | succ n ih =>
    simp only [bitSetValue] at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem bitSet_sparse (n : ℕ) (S : Finset ℕ)
    (hb : S ⊆ Finset.range n) (hc : S.card < n) :
    bitSetValue S < 2^n-1 := by
  have hbound := bitSet_bound n S hb
  by_contra hn
  have hf := bitSet_full n
  have he : bitSetValue S = bitSetValue (Finset.range n) := by omega
  have hS := bitSet_injective n S (Finset.range n) hb (fun _ h => h) he
  rw [hS, Finset.card_range] at hc
  omega

theorem bitSet_residue_unique (n : ℕ) (A B : Finset ℕ)
    (ha : A ⊆ Finset.range n) (hb : B ⊆ Finset.range n)
    (hca : A.card < n) (hcb : B.card < n)
    (hv : bitSetValue A % (2^n-1) = bitSetValue B % (2^n-1)) :
    A = B := by
  rw [Nat.mod_eq_of_lt (bitSet_sparse n A ha hca),
    Nat.mod_eq_of_lt (bitSet_sparse n B hb hcb)] at hv
  exact bitSet_injective n A B ha hb hv

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.bitSum_append_065
#print axioms HackingMath.CoefficientBridge.split_mem_065
#print axioms HackingMath.CoefficientBridge.split_duplicate_065
#print axioms HackingMath.CoefficientBridge.carry_anywhere_065
#print axioms HackingMath.CoefficientBridge.carry_step_065
#print axioms HackingMath.CoefficientBridge.normalize_exists_065
#print axioms HackingMath.CoefficientBridge.bitSet_split
#print axioms HackingMath.CoefficientBridge.erase_top_bounded
#print axioms HackingMath.CoefficientBridge.bitSet_bound
#print axioms HackingMath.CoefficientBridge.bitSet_injective
#print axioms HackingMath.CoefficientBridge.bitSet_full
#print axioms HackingMath.CoefficientBridge.bitSet_sparse
#print axioms HackingMath.CoefficientBridge.bitSet_residue_unique


/- Experiment 067: convert normalized lists to finite supports and
   establish a unique canonical sparse support for arbitrary input. -/
namespace HackingMath.CoefficientBridge

theorem bitSum_toFinset (xs : List ℕ) (hd : xs.Nodup) :
    bitSetValue xs.toFinset = bitSum xs := by
  induction xs with
  | nil => simp [bitSetValue, bitSum]
  | cons p xs ih =>
    have h := List.nodup_cons.mp hd
    have hp : p ∉ xs.toFinset := by simpa using h.1
    rw [List.toFinset_cons, bitSetValue, Finset.sum_insert hp]
    change 2^p + bitSetValue xs.toFinset = bitSum (p :: xs)
    rw [ih h.2]
    rfl

theorem normalized_support_unique (n : ℕ) (hn : 2 ≤ n)
    (xs : List ℕ) (hb : ∀ p ∈ xs, p < n) (hl : xs.length < n) :
    ∃! S : Finset ℕ, S ⊆ Finset.range n ∧ S.card < n ∧
      bitSetValue S % (2^n-1) = bitSum xs % (2^n-1) := by
  obtain ⟨ys, hd, hlen, hyb, hyr⟩ :=
    normalize_exists_065 n hn xs.length xs rfl hb
  have hsub : ys.toFinset ⊆ Finset.range n := by
    intro p hp
    exact Finset.mem_range.mpr (hyb p (List.mem_toFinset.mp hp))
  have hcard : ys.toFinset.card < n := by
    rw [List.toFinset_card_of_nodup hd]
    omega
  have hres : bitSetValue ys.toFinset % (2^n-1) =
      bitSum xs % (2^n-1) := by
    rw [bitSum_toFinset ys hd]
    exact hyr
  refine ⟨ys.toFinset, ⟨hsub,hcard,hres⟩, ?_⟩
  intro T hT
  exact bitSet_residue_unique n T ys.toFinset hT.1 hsub hT.2.1 hcard
    (hT.2.2.trans hres.symm)

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.bitSum_toFinset
#print axioms HackingMath.CoefficientBridge.normalized_support_unique


/- Experiment 068: actual high-gap support constraints. We rule out
   five distinct bits against any four-bit input, and classify the
   normalized support of two cyclic adjacent pairs. -/
namespace HackingMath.CoefficientBridge

theorem nodup_lists_residue_support (n : ℕ) (xs ys : List ℕ)
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hxb : ∀ p ∈ xs, p < n) (hyb : ∀ p ∈ ys, p < n)
    (hxl : xs.length < n) (hyl : ys.length < n)
    (hv : bitSum xs % (2^n-1) = bitSum ys % (2^n-1)) :
    xs.toFinset = ys.toFinset := by
  apply bitSet_residue_unique n xs.toFinset ys.toFinset
  · intro p hp
    exact Finset.mem_range.mpr (hxb p (List.mem_toFinset.mp hp))
  · intro p hp
    exact Finset.mem_range.mpr (hyb p (List.mem_toFinset.mp hp))
  · rw [List.toFinset_card_of_nodup hx]
    exact hxl
  · rw [List.toFinset_card_of_nodup hy]
    exact hyl
  · rw [bitSum_toFinset xs hx, bitSum_toFinset ys hy]
    exact hv

theorem distinct_left_length_bound (n : ℕ) (hn : 2 ≤ n)
    (xs ys : List ℕ) (hx : xs.Nodup)
    (hxb : ∀ p ∈ xs, p < n) (hyb : ∀ p ∈ ys, p < n)
    (hxl : xs.length < n) (hyl : ys.length < n)
    (hv : bitSum xs % (2^n-1) = bitSum ys % (2^n-1)) :
    xs.length ≤ ys.length := by
  obtain ⟨zs, hz, hlen, hzb, hr⟩ :=
    normalize_exists_065 n hn ys.length ys rfl hyb
  have he := nodup_lists_residue_support n xs zs hx hz hxb hzb hxl
    (by omega) (hv.trans hr.symm)
  have hc := congrArg Finset.card he
  rw [List.toFinset_card_of_nodup hx, List.toFinset_card_of_nodup hz] at hc
  omega

theorem high_left_duplicate (n s l p : ℕ) (ys : List ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hl : l < n) (hp : p < n)
    (hlp : l ≠ p) (hyb : ∀ q ∈ ys, q < n) (hyl : ys.length ≤ 4)
    (hv : bitSum [1,s,s+2,l,p] % (2^n-1) = bitSum ys % (2^n-1)) :
    l=1 ∨ l=s ∨ l=s+2 ∨ p=1 ∨ p=s ∨ p=s+2 := by
  by_contra hc
  have h1 : l ≠ 1 := by omega
  have h2 : l ≠ s := by omega
  have h3 : l ≠ s+2 := by omega
  have h4 : p ≠ 1 := by omega
  have h5 : p ≠ s := by omega
  have h6 : p ≠ s+2 := by omega
  have hd : ([1,s,s+2,l,p] : List ℕ).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true, or_false]
    omega
  have hb : ∀ q ∈ ([1,s,s+2,l,p] : List ℕ), q < n := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have h := distinct_left_length_bound n (by omega) [1,s,s+2,l,p] ys
    hd hb hyb (by simp; omega) (by omega) hv
  simp at h
  omega

def cyclicNext (n u : ℕ) : ℕ := (u+1)%n

theorem cyclicNext_lt (n u : ℕ) (hn : 2 ≤ n) :
    cyclicNext n u < n := Nat.mod_lt _ (by omega)

theorem cyclicNext_cases (n u : ℕ) (hu : u < n) :
    (u+1<n ∧ cyclicNext n u=u+1) ∨
    (u+1=n ∧ cyclicNext n u=0) := by
  unfold cyclicNext
  by_cases h : u+1<n
  · exact Or.inl ⟨h,Nat.mod_eq_of_lt h⟩
  · have he : u+1=n := by omega
    exact Or.inr ⟨he,by rw [he,Nat.mod_self]⟩

theorem cyclicNext_ne (n u : ℕ) (hn : 2 ≤ n) (hu : u < n) :
    cyclicNext n u ≠ u := by
  have h := cyclicNext_cases n u hu
  omega

theorem cyclicNext_injective (n u v : ℕ) (hu : u<n) (hv : v<n)
    (he : cyclicNext n u = cyclicNext n v) : u=v := by
  have h1 := cyclicNext_cases n u hu
  have h2 := cyclicNext_cases n v hv
  omega

theorem cyclic_edge_pair_equal (n u : ℕ) (hn : 2 ≤ n) (hu : u<n) :
    bitSum [u,cyclicNext n u,u,cyclicNext n u]%(2^n-1) =
      bitSum [cyclicNext n u, cyclicNext n (cyclicNext n u)]%(2^n-1) := by
  let v := cyclicNext n u
  have hv : v<n := cyclicNext_lt n u hn
  change bitSum [u,v,u,v]%(2^n-1) = bitSum [v,cyclicNext n v]%(2^n-1)
  calc
    _ = bitSum [u,u,v,v]%(2^n-1) := by
      simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      congr 1 <;> ac_rfl
    _ = bitSum [v,v,v]%(2^n-1) := cyclic_carry_list n u [v,v] hn hu
    _ = bitSum [cyclicNext n v,v]%(2^n-1) := cyclic_carry_list n v [v] hn hv
    _ = _ := by
      simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      congr 1 <;> ac_rfl

theorem cyclic_edge_pair_adjacent (n u : ℕ) (hn : 2 ≤ n) :
    bitSum [u,cyclicNext n u,cyclicNext n u,cyclicNext n (cyclicNext n u)]%(2^n-1) =
      bitSum [u,cyclicNext n (cyclicNext n (cyclicNext n u))]%(2^n-1) := by
  let v := cyclicNext n u
  let w := cyclicNext n v
  have hv : v<n := cyclicNext_lt n u hn
  have hw : w<n := cyclicNext_lt n v hn
  change bitSum [u,v,v,w]%(2^n-1) = bitSum [u,cyclicNext n w]%(2^n-1)
  calc
    _ = bitSum [v,v,w,u]%(2^n-1) := by
      simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      congr 1 <;> ac_rfl
    _ = bitSum [w,w,u]%(2^n-1) := cyclic_carry_list n v [w,u] hn hv
    _ = bitSum [cyclicNext n w,u]%(2^n-1) := cyclic_carry_list n w [u] hn hw
    _ = _ := by
      simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      congr 1 <;> ac_rfl

theorem cyclic_edge_pair_disjoint (n u t : ℕ) (hn : 2 ≤ n)
    (hu : u<n) (ht : t<n) (hne : u≠t)
    (h1 : cyclicNext n u ≠ t) (h2 : cyclicNext n t ≠ u) :
    ([u,cyclicNext n u,t,cyclicNext n t] : List ℕ).Nodup := by
  have hu' := cyclicNext_ne n u hn hu
  have ht' := cyclicNext_ne n t hn ht
  have h3 : cyclicNext n u ≠ cyclicNext n t :=
    fun he => hne (cyclicNext_injective n u t hu ht he)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,
    not_false_eq_true,List.nodup_nil,and_true,or_false]
  omega

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.nodup_lists_residue_support
#print axioms HackingMath.CoefficientBridge.distinct_left_length_bound
#print axioms HackingMath.CoefficientBridge.high_left_duplicate
#print axioms HackingMath.CoefficientBridge.cyclicNext_lt
#print axioms HackingMath.CoefficientBridge.cyclicNext_cases
#print axioms HackingMath.CoefficientBridge.cyclicNext_ne
#print axioms HackingMath.CoefficientBridge.cyclicNext_injective
#print axioms HackingMath.CoefficientBridge.cyclic_edge_pair_equal
#print axioms HackingMath.CoefficientBridge.cyclic_edge_pair_adjacent
#print axioms HackingMath.CoefficientBridge.cyclic_edge_pair_disjoint


/- Experiment 069: classify the left after its first carry. -/
namespace HackingMath.CoefficientBridge

theorem support_match_length (n : ℕ) (xs ys : List ℕ)
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hxb : ∀ p ∈ xs, p < n) (hyb : ∀ p ∈ ys, p < n)
    (hxl : xs.length < n) (hyl : ys.length < n)
    (hv : bitSum xs % (2^n-1) = bitSum ys % (2^n-1)) :
    xs.length = ys.length ∧ xs.toFinset = ys.toFinset := by
  have he := nodup_lists_residue_support n xs ys hx hy hxb hyb hxl hyl hv
  have hc := congrArg Finset.card he
  rw [List.toFinset_card_of_nodup hx,List.toFinset_card_of_nodup hy] at hc
  exact ⟨hc,he⟩

theorem carry_four_first (n a b c : ℕ) (hn : 2 ≤ n) (ha : a<n) :
    bitSum [a,b,c,a]%(2^n-1) = bitSum [cyclicNext n a,b,c]%(2^n-1) := by
  calc
    _ = bitSum [a,a,b,c]%(2^n-1) := by
      simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      congr 1 <;> ac_rfl
    _ = _ := cyclic_carry_list n a [b,c] hn ha

theorem carry_four_second (n a b c : ℕ) (hn : 2 ≤ n) (hb : b<n) :
    bitSum [a,b,c,b]%(2^n-1) = bitSum [cyclicNext n b,a,c]%(2^n-1) := by
  calc
    _ = bitSum [b,b,a,c]%(2^n-1) := by
      simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      congr 1 <;> ac_rfl
    _ = _ := cyclic_carry_list n b [a,c] hn hb

theorem carry_four_third (n a b c : ℕ) (hn : 2 ≤ n) (hc : c<n) :
    bitSum [a,b,c,c]%(2^n-1) = bitSum [cyclicNext n c,a,b]%(2^n-1) := by
  calc
    _ = bitSum [c,c,a,b]%(2^n-1) := by
      simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      congr 1 <;> ac_rfl
    _ = _ := cyclic_carry_list n c [a,b] hn hc

theorem left_swap_added (n s l p : ℕ) :
    bitSum [1,s,s+2,l,p]%(2^n-1) = bitSum [1,s,s+2,p,l]%(2^n-1) := by
  simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  congr 1 <;> ac_rfl


theorem high_left_first_one (n s r : ℕ) (hs : 4 ≤ s) (hn : 2*s ≤ n) :
    bitSum [1,s,s+2,1,r]%(2^n-1) = bitSum [2,s,s+2,r]%(2^n-1) := by
  have hc := cyclic_carry_list n (1) [s,s+2,r] (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (show 1+1<n by omega)] at hc
  calc
    _ = bitSum [1,1,s,s+2,r]%(2^n-1) := by
      simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      congr 1 <;> ac_rfl
    _ = _ := by
      refine hc.trans ?_
      simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] <;> (congr 1 <;> ac_rfl)

theorem high_left_first_middle (n s r : ℕ) (hs : 4 ≤ s) (hn : 2*s ≤ n) :
    bitSum [1,s,s+2,s,r]%(2^n-1) = bitSum [1,s+1,s+2,r]%(2^n-1) := by
  have hc := cyclic_carry_list n (s) [1,s+2,r] (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (show s+1<n by omega)] at hc
  calc
    _ = bitSum [s,s,1,s+2,r]%(2^n-1) := by
      simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      congr 1 <;> ac_rfl
    _ = _ := by
      refine hc.trans ?_
      simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] <;> (congr 1 <;> ac_rfl)

theorem high_left_first_last (n s r : ℕ) (hs : 4 ≤ s) (hn : 2*s ≤ n) :
    bitSum [1,s,s+2,s+2,r]%(2^n-1) = bitSum [1,s,s+3,r]%(2^n-1) := by
  have hc := cyclic_carry_list n (s+2) [1,s,r] (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (show s+2+1<n by omega)] at hc
  calc
    _ = bitSum [s+2,s+2,1,s,r]%(2^n-1) := by
      simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      congr 1 <;> ac_rfl
    _ = _ := by
      refine hc.trans ?_
      simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] <;> (congr 1 <;> ac_rfl)

theorem high_left_after_one (n s r : ℕ) (ys : List ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hr : r<n)
    (hy : ys.Nodup) (hyb : ∀ q ∈ ys, q<n)
    (hyl : ys.length=2 ∨ ys.length=4)
    (hv : bitSum [2,s,s+2,r]%(2^n-1) = bitSum ys%(2^n-1)) :
    ys.length=4 ∧ ys.toFinset = ([2,s,s+2,r] : List ℕ).toFinset ∧ r≠2 ∧ r≠s ∧ r≠s+2 := by
  by_cases h0 : r=2
  · subst r
    have hc := carry_four_first n (2) (s) (s+2) (by omega) (by omega)
    have hnext := cyclicNext_cases n (2) (by omega)
    have hbnext := cyclicNext_lt n (2) (by omega)
    have hm := support_match_length n [cyclicNext n (2),s,s+2] ys
      (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; omega) hy (by intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) hyb
      (by simp; omega) (by omega) (hc.symm.trans hv)
    simp at hm
    omega
  ·
    by_cases h1 : r=s
    · subst r
      have hc := carry_four_second n (2) (s) (s+2) (by omega) (by omega)
      have hnext := cyclicNext_cases n (s) (by omega)
      have hbnext := cyclicNext_lt n (s) (by omega)
      have hm := support_match_length n [cyclicNext n (s),2,s+2] ys
        (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; omega) hy (by intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) hyb
        (by simp; omega) (by omega) (hc.symm.trans hv)
      simp at hm
      omega
    ·
      by_cases h2 : r=s+2
      · subst r
        have hc := carry_four_third n (2) (s) (s+2) (by omega) (by omega)
        have hnext := cyclicNext_cases n (s+2) (by omega)
        have hbnext := cyclicNext_lt n (s+2) (by omega)
        have hm := support_match_length n [cyclicNext n (s+2),2,s] ys
          (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; omega) hy (by intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) hyb
          (by simp; omega) (by omega) (hc.symm.trans hv)
        simp at hm
        omega
      ·
        have hm := support_match_length n [2,s,s+2,r] ys (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; omega) hy
          (by intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) hyb (by simp; omega) (by omega) hv
        have h4 : ys.length=4 := by simpa using hm.1.symm
        exact ⟨h4,hm.2.symm,h0,h1,h2⟩

theorem high_left_after_middle (n s r : ℕ) (ys : List ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hr : r<n)
    (hy : ys.Nodup) (hyb : ∀ q ∈ ys, q<n)
    (hyl : ys.length=2 ∨ ys.length=4)
    (hv : bitSum [1,s+1,s+2,r]%(2^n-1) = bitSum ys%(2^n-1)) :
    (ys.length=4 ∧ ys.toFinset = ([1,s+1,s+2,r] : List ℕ).toFinset ∧ r≠1 ∧ r≠s+1 ∧ r≠s+2) ∨ (r=s+1 ∧ ys.toFinset = ([1,s+3] : List ℕ).toFinset) := by
  by_cases h0 : r=1
  · subst r
    have hc := carry_four_first n (1) (s+1) (s+2) (by omega) (by omega)
    have hnext := cyclicNext_cases n (1) (by omega)
    have hbnext := cyclicNext_lt n (1) (by omega)
    have hm := support_match_length n [cyclicNext n (1),s+1,s+2] ys
      (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; omega) hy (by intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) hyb
      (by simp; omega) (by omega) (hc.symm.trans hv)
    simp at hm
    omega
  ·
    by_cases h1 : r=s+1
    · subst r
      have hc := carry_four_second n (1) (s+1) (s+2) (by omega) (by omega)
      have hnext : cyclicNext n (s+1)=s+2 := Nat.mod_eq_of_lt (by omega)
      rw [hnext] at hc
      have hd := cyclic_carry_list n (s+2) [1] (by omega) (by omega)
      rw [Nat.mod_eq_of_lt (show s+2+1<n by omega)] at hd
      have he : bitSum [s+2,1,s+2]%(2^n-1) = bitSum [s+2,s+2,1]%(2^n-1) := by
        simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
        congr 1 <;> ac_rfl
      have hf : bitSum [s+3,1]%(2^n-1) = bitSum [1,s+3]%(2^n-1) := by
        simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
        congr 1 <;> ac_rfl
      have hm := support_match_length n [1,s+3] ys (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; omega) hy
        (by intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) hyb (by simp; omega) (by omega)
        ((hc.trans (he.trans (hd.trans hf))).symm.trans hv)
      exact Or.inr ⟨rfl,hm.2.symm⟩
    ·
      by_cases h2 : r=s+2
      · subst r
        have hc := carry_four_third n (1) (s+1) (s+2) (by omega) (by omega)
        have hnext := cyclicNext_cases n (s+2) (by omega)
        have hbnext := cyclicNext_lt n (s+2) (by omega)
        have hm := support_match_length n [cyclicNext n (s+2),1,s+1] ys
          (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; omega) hy (by intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) hyb
          (by simp; omega) (by omega) (hc.symm.trans hv)
        simp at hm
        omega
      ·
        have hm := support_match_length n [1,s+1,s+2,r] ys (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; omega) hy
          (by intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) hyb (by simp; omega) (by omega) hv
        have h4 : ys.length=4 := by simpa using hm.1.symm
        exact Or.inl ⟨h4,hm.2.symm,h0,h1,h2⟩

theorem high_left_after_last (n s r : ℕ) (ys : List ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hr : r<n)
    (hy : ys.Nodup) (hyb : ∀ q ∈ ys, q<n)
    (hyl : ys.length=2 ∨ ys.length=4)
    (hv : bitSum [1,s,s+3,r]%(2^n-1) = bitSum ys%(2^n-1)) :
    ys.length=4 ∧ ys.toFinset = ([1,s,s+3,r] : List ℕ).toFinset ∧ r≠1 ∧ r≠s ∧ r≠s+3 := by
  by_cases h0 : r=1
  · subst r
    have hc := carry_four_first n (1) (s) (s+3) (by omega) (by omega)
    have hnext := cyclicNext_cases n (1) (by omega)
    have hbnext := cyclicNext_lt n (1) (by omega)
    have hm := support_match_length n [cyclicNext n (1),s,s+3] ys
      (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; omega) hy (by intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) hyb
      (by simp; omega) (by omega) (hc.symm.trans hv)
    simp at hm
    omega
  ·
    by_cases h1 : r=s
    · subst r
      have hc := carry_four_second n (1) (s) (s+3) (by omega) (by omega)
      have hnext := cyclicNext_cases n (s) (by omega)
      have hbnext := cyclicNext_lt n (s) (by omega)
      have hm := support_match_length n [cyclicNext n (s),1,s+3] ys
        (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; omega) hy (by intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) hyb
        (by simp; omega) (by omega) (hc.symm.trans hv)
      simp at hm
      omega
    ·
      by_cases h2 : r=s+3
      · subst r
        have hc := carry_four_third n (1) (s) (s+3) (by omega) (by omega)
        have hnext := cyclicNext_cases n (s+3) (by omega)
        have hbnext := cyclicNext_lt n (s+3) (by omega)
        have hm := support_match_length n [cyclicNext n (s+3),1,s] ys
          (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; omega) hy (by intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) hyb
          (by simp; omega) (by omega) (hc.symm.trans hv)
        simp at hm
        omega
      ·
        have hm := support_match_length n [1,s,s+3,r] ys (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; omega) hy
          (by intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; omega) hyb (by simp; omega) (by omega) hv
        have h4 : ys.length=4 := by simpa using hm.1.symm
        exact ⟨h4,hm.2.symm,h0,h1,h2⟩

theorem high_left_even_classify (n s l p : ℕ) (ys : List ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hl : l<n) (hp : p<n) (hlp : l≠p)
    (hy : ys.Nodup) (hyb : ∀ q ∈ ys, q<n)
    (hyl : ys.length=2 ∨ ys.length=4)
    (hv : bitSum [1,s,s+2,l,p]%(2^n-1) = bitSum ys%(2^n-1)) :
    (∃ r, ((l=1 ∧ p=r) ∨ (p=1 ∧ l=r)) ∧ ys.length=4 ∧
      ys.toFinset = ([2,s,s+2,r] : List ℕ).toFinset ∧ r≠2 ∧ r≠s ∧ r≠s+2) ∨
    (∃ r, ((l=s ∧ p=r) ∨ (p=s ∧ l=r)) ∧ ys.length=4 ∧
      ys.toFinset = ([1,s+1,s+2,r] : List ℕ).toFinset ∧ r≠1 ∧ r≠s+1 ∧ r≠s+2) ∨
    (∃ r, ((l=s+2 ∧ p=r) ∨ (p=s+2 ∧ l=r)) ∧ ys.length=4 ∧
      ys.toFinset = ([1,s,s+3,r] : List ℕ).toFinset ∧ r≠1 ∧ r≠s ∧ r≠s+3) ∨
    (((l=s ∧ p=s+1) ∨ (p=s ∧ l=s+1)) ∧
      ys.toFinset = ([1,s+3] : List ℕ).toFinset) := by
  have hd := high_left_duplicate n s l p ys hs hn hl hp hlp hyb (by omega) hv
  rcases hd with h | h | h | h | h | h
  · subst l
    have hc := high_left_after_one n s p ys hs hn hp hy hyb hyl
      ((high_left_first_one n s p hs hn).symm.trans hv)
    exact Or.inl ⟨p,Or.inl ⟨rfl,rfl⟩,hc⟩
  · subst l
    have hc := high_left_after_middle n s p ys hs hn hp hy hyb hyl
      ((high_left_first_middle n s p hs hn).symm.trans hv)
    rcases hc with hc | ⟨he,hf⟩
    · exact Or.inr (Or.inl ⟨p,Or.inl ⟨rfl,rfl⟩,hc⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨rfl,he⟩,hf⟩))
  · subst l
    have hc := high_left_after_last n s p ys hs hn hp hy hyb hyl
      ((high_left_first_last n s p hs hn).symm.trans hv)
    exact Or.inr (Or.inr (Or.inl ⟨p,Or.inl ⟨rfl,rfl⟩,hc⟩))
  · subst p
    have hv' := (left_swap_added n s l (1)).symm.trans hv
    have hc := high_left_after_one n s l ys hs hn hl hy hyb hyl
      ((high_left_first_one n s l hs hn).symm.trans hv')
    exact Or.inl ⟨l,Or.inr ⟨rfl,rfl⟩,hc⟩
  · subst p
    have hv' := (left_swap_added n s l (s)).symm.trans hv
    have hc := high_left_after_middle n s l ys hs hn hl hy hyb hyl
      ((high_left_first_middle n s l hs hn).symm.trans hv')
    rcases hc with hc | ⟨he,hf⟩
    · exact Or.inr (Or.inl ⟨l,Or.inr ⟨rfl,rfl⟩,hc⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨rfl,he⟩,hf⟩))
  · subst p
    have hv' := (left_swap_added n s l (s+2)).symm.trans hv
    have hc := high_left_after_last n s l ys hs hn hl hy hyb hyl
      ((high_left_first_last n s l hs hn).symm.trans hv')
    exact Or.inr (Or.inr (Or.inl ⟨l,Or.inr ⟨rfl,rfl⟩,hc⟩))

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.support_match_length
#print axioms HackingMath.CoefficientBridge.carry_four_first
#print axioms HackingMath.CoefficientBridge.carry_four_second
#print axioms HackingMath.CoefficientBridge.carry_four_third
#print axioms HackingMath.CoefficientBridge.left_swap_added
#print axioms HackingMath.CoefficientBridge.high_left_first_one
#print axioms HackingMath.CoefficientBridge.high_left_first_middle
#print axioms HackingMath.CoefficientBridge.high_left_first_last
#print axioms HackingMath.CoefficientBridge.high_left_after_one
#print axioms HackingMath.CoefficientBridge.high_left_after_middle
#print axioms HackingMath.CoefficientBridge.high_left_after_last
#print axioms HackingMath.CoefficientBridge.high_left_even_classify


/- Experiment 070: join canonical left supports with the right edge pairs.
   All declarations below are candidates until CI succeeds. -/
namespace HackingMath.CoefficientBridge

theorem support_membership_transfer (xs ys : List ℕ)
    (h : xs.toFinset = ys.toFinset) (x : ℕ) : x ∈ xs ↔ x ∈ ys := by
  simpa only [List.mem_toFinset] using
    (show x ∈ xs.toFinset ↔ x ∈ ys.toFinset by rw [h])

set_option maxHeartbeats 2000000 in
theorem three_in_two_edges (a b c u v t w : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ [u,v,t,w]) (hb : b ∈ [u,v,t,w]) (hc : c ∈ [u,v,t,w]) :
    ((u=a ∧ v=b) ∨ (u=b ∧ v=a) ∨ (u=a ∧ v=c) ∨
      (u=c ∧ v=a) ∨ (u=b ∧ v=c) ∨ (u=c ∧ v=b)) ∨
    ((t=a ∧ w=b) ∨ (t=b ∧ w=a) ∨ (t=a ∧ w=c) ∨
      (t=c ∧ w=a) ∨ (t=b ∧ w=c) ∨ (t=c ∧ w=b)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb hc
  rcases ha with h1 | h1 | h1 | h1 <;>
    rcases hb with h2 | h2 | h2 | h2 <;>
    rcases hc with h3 | h3 | h3 | h3 <;> subst_vars <;> simp_all

set_option maxHeartbeats 2000000 in
theorem high_four_edges_shape (n s a b c r u t : ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hu : u<n) (ht : t<n)
    (htr : (a=2 ∧ b=s ∧ c=s+2) ∨
      (a=1 ∧ b=s+1 ∧ c=s+2) ∨ (a=1 ∧ b=s ∧ c=s+3))
    (hra : r≠a) (hrb : r≠b) (hrc : r≠c)
    (he : ([u,cyclicNext n u,t,cyclicNext n t] : List ℕ).toFinset =
      ([a,b,c,r] : List ℕ).toFinset) :
    a=1 ∧ b=s+1 ∧ c=s+2 ∧
      ((r=0 ∧ ((u=0 ∧ t=s+1) ∨ (u=s+1 ∧ t=0))) ∨
       (r=2 ∧ ((u=1 ∧ t=s+1) ∨ (u=s+1 ∧ t=1)))) := by
  have ha := (support_membership_transfer _ _ he a).2 (by simp)
  have hb := (support_membership_transfer _ _ he b).2 (by simp)
  have hc := (support_membership_transfer _ _ he c).2 (by simp)
  have hr := (support_membership_transfer _ _ he r).2 (by simp)
  have hpair := three_in_two_edges a b c u (cyclicNext n u) t (cyclicNext n t)
    (by omega) (by omega) (by omega) ha hb hc
  have hun := cyclicNext_cases n u hu
  have htn := cyclicNext_cases n t ht
  have hstarts : a=1 ∧ b=s+1 ∧ c=s+2 ∧ (u=s+1 ∨ t=s+1) := by
    rcases htr with h | h | h <;>
      rcases hpair with h | h <;> omega
  obtain ⟨ha',hb',hc',hstart⟩ := hstarts
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hr
  rcases hstart with h | h <;> omega

theorem high_two_bit_shape (n s l p : ℕ) (ys : List ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hl : l<n) (hp : p<n) (hlp : l≠p)
    (hy : ys.Nodup) (hyb : ∀ q ∈ ys, q<n) (hyl : ys.length=2)
    (hv : bitSum [1,s,s+2,l,p]%(2^n-1) = bitSum ys%(2^n-1)) :
    ((l=s ∧ p=s+1) ∨ (p=s ∧ l=s+1)) ∧
      ys.toFinset = ([1,s+3] : List ℕ).toFinset := by
  rcases high_left_even_classify n s l p ys hs hn hl hp hlp hy hyb
    (Or.inl hyl) hv with h | h | h | h
  · obtain ⟨r,_,hh,_⟩ := h; omega
  · obtain ⟨r,_,hh,_⟩ := h; omega
  · obtain ⟨r,_,hh,_⟩ := h; omega
  · exact h

theorem high_direct_list_exclude (n s l p u : ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hl : l<n) (hp : p<n)
    (hlp : l≠p) (hu : u<n) :
    bitSum [1,s,s+2,l,p]%(2^n-1) ≠
      bitSum [u,cyclicNext n u]%(2^n-1) := by
  intro hv
  have hnext := cyclicNext_ne n u (by omega) hu
  have hnb := cyclicNext_lt n u (by omega)
  have h := high_two_bit_shape n s l p [u,cyclicNext n u] hs hn hl hp hlp
    (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; exact Ne.symm hnext) (by intro q hq; simp at hq; omega) (by simp) hv
  have h1 := (support_membership_transfer _ _ h.2 1).2 (by simp)
  have h2 := (support_membership_transfer _ _ h.2 (s+3)).2 (by simp)
  have hc := cyclicNext_cases n u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h1 h2
  omega

theorem high_four_bit_shape (n s l p u t : ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hl : l<n) (hp : p<n)
    (hlp : l≠p) (hu : u<n) (ht : t<n) (hne : u≠t)
    (h1 : cyclicNext n u ≠ t) (h2 : cyclicNext n t ≠ u)
    (hv : bitSum [1,s,s+2,l,p]%(2^n-1) =
      bitSum [u,cyclicNext n u,t,cyclicNext n t]%(2^n-1)) :
    (((l=0 ∧ p=s) ∨ (l=s ∧ p=0)) ∧
      ((u=0 ∧ t=s+1) ∨ (u=s+1 ∧ t=0))) ∨
    (((l=2 ∧ p=s) ∨ (l=s ∧ p=2)) ∧
      ((u=1 ∧ t=s+1) ∨ (u=s+1 ∧ t=1))) := by
  let ys := [u,cyclicNext n u,t,cyclicNext n t]
  have hy : ys.Nodup := cyclic_edge_pair_disjoint n u t (by omega) hu ht hne h1 h2
  have hun := cyclicNext_lt n u (by omega)
  have htn := cyclicNext_lt n t (by omega)
  have hyb : ∀ q ∈ ys, q<n := by
    intro q hq
    simp only [ys,List.mem_cons,List.not_mem_nil,or_false] at hq
    omega
  have hc := high_left_even_classify n s l p ys hs hn hl hp hlp hy hyb
    (Or.inr (by rfl)) hv
  rcases hc with h | h | h | h
  · obtain ⟨r,hor,hlen,he,hr1,hr2,hr3⟩ := h
    have hf := high_four_edges_shape n s 2 s (s+2) r u t hs hn hu ht
      (by omega) hr1 hr2 hr3 he
    omega
  · obtain ⟨r,hor,hlen,he,hr1,hr2,hr3⟩ := h
    have hf := high_four_edges_shape n s 1 (s+1) (s+2) r u t hs hn hu ht
      (by omega) hr1 hr2 hr3 he
    omega
  · obtain ⟨r,hor,hlen,he,hr1,hr2,hr3⟩ := h
    have hf := high_four_edges_shape n s 1 s (s+3) r u t hs hn hu ht
      (by omega) hr1 hr2 hr3 he
    omega
  · have hcard := congrArg Finset.card h.2
    have hd : ([1,s+3] : List ℕ).Nodup := by simp <;> omega
    rw [List.toFinset_card_of_nodup hy,List.toFinset_card_of_nodup hd] at hcard
    simp [ys] at hcard

theorem next_three_ne (n u : ℕ) (hn : 8 ≤ n) (hu : u<n) :
    cyclicNext n (cyclicNext n (cyclicNext n u)) ≠ u := by
  have h1 := cyclicNext_lt n u (by omega)
  have h2 := cyclicNext_lt n (cyclicNext n u) (by omega)
  have h3 := cyclicNext_cases n u hu
  have h4 := cyclicNext_cases n (cyclicNext n u) h1
  have h5 := cyclicNext_cases n (cyclicNext n (cyclicNext n u)) h2
  omega

theorem high_adjacent_product_exclude (n s i j l p u t : ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hi : 1 ≤ i) (hi2 : 2*i ≤ n)
    (hj : j < i) (hl : l<n) (hp : p<n) (hlp : l≠p)
    (hu : u<n) (ht : t<n) (hpi : p=(i+l)%n) (hui : u=(j+l)%n)
    (hadj : cyclicNext n u=t ∨ cyclicNext n t=u)
    (hv : bitSum [1,s,s+2,l,p]%(2^n-1) =
      bitSum [u,cyclicNext n u,t,cyclicNext n t]%(2^n-1)) : False := by
  rcases hadj with hadj | hadj
  · subst t
    have hr := hv.trans (cyclic_edge_pair_adjacent n u (by omega))
    let w := cyclicNext n (cyclicNext n (cyclicNext n u))
    have hwb : w<n := cyclicNext_lt _ _ (by omega)
    have hw : w≠u := next_three_ne n u (by omega) hu
    have he := high_two_bit_shape n s l p [u,w] hs hn hl hp hlp
      (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; exact Ne.symm hw) (by intro q hq; simp at hq; omega) (by simp) hr
    have hi' := high_two_bit_indices n s i j l p u hs hn hi hi2 hj hl hpi hui (by rcases he.1 with h | h <;> omega)
    have h1 := (support_membership_transfer _ _ he.2 1).2 (by simp)
    have hsu : u=s := hi'.2.2.2
    have hw' : w=s+3 := by
      dsimp [w,cyclicNext]
      rw [hsu,Nat.mod_eq_of_lt (show s+1<n by omega),
        Nat.mod_eq_of_lt (show s+1+1<n by omega),
        Nat.mod_eq_of_lt (show s+1+1+1<n by omega)] <;> omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    omega
  · have hswap : bitSum [u,cyclicNext n u,t,cyclicNext n t]%(2^n-1) =
      bitSum [t,cyclicNext n t,u,cyclicNext n u]%(2^n-1) := by
      simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      congr 1 <;> ac_rfl
    have hswap' := hv.trans hswap
    rw [← hadj] at hswap'
    have hr := hswap'.trans (cyclic_edge_pair_adjacent n t (by omega))
    let w := cyclicNext n (cyclicNext n (cyclicNext n t))
    have hwb : w<n := cyclicNext_lt _ _ (by omega)
    have hw : w≠t := next_three_ne n t (by omega) ht
    have he := high_two_bit_shape n s l p [t,w] hs hn hl hp hlp
      (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true,or_false]; exact Ne.symm hw) (by intro q hq; simp at hq; omega) (by simp) hr
    have hi' := high_two_bit_indices n s i j l p u hs hn hi hi2 hj hl hpi hui (by rcases he.1 with h | h <;> omega)
    have hsu : u=s := hi'.2.2.2
    have htcase := cyclicNext_cases n t ht
    have htt : t+1=s := by omega
    have hw' : w=s+2 := by
      dsimp [w,cyclicNext]
      rw [htt,Nat.mod_eq_of_lt (show s<n by omega),
        Nat.mod_eq_of_lt (show s+1<n by omega),
        Nat.mod_eq_of_lt (show s+1+1<n by omega)] <;> omega
    have h1 := (support_membership_transfer _ _ he.2 1).2 (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    omega

theorem high_product_list_isolation (n s i j l t : ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hi : 1 ≤ i) (hi2 : 2*i ≤ n)
    (hj : j < i) (hl : l<n) (ht : t<n)
    (hv : bitSum [1,s,s+2,l,(i+l)%n]%(2^n-1) =
      bitSum [(j+l)%n,cyclicNext n ((j+l)%n),t,cyclicNext n t]%(2^n-1)) :
    (i=s ∧ j=0 ∧ l=0 ∧ t=s+1) ∨
    (n=2*s ∧ i=s ∧ j=1 ∧ l=s ∧ t=0) := by
  let p := (i+l)%n
  let u := (j+l)%n
  have hp : p<n := Nat.mod_lt _ (by omega)
  have hu : u<n := Nat.mod_lt _ (by omega)
  have hpc := sum_index_mod_cases n i l (by omega) hl
  change (i+l < n ∧ p=i+l) ∨ (n ≤ i+l ∧ p=i+l-n) at hpc
  have hlp : l≠p := by omega
  change bitSum [1,s,s+2,l,p]%(2^n-1) =
      bitSum [u,cyclicNext n u,t,cyclicNext n t]%(2^n-1) at hv
  by_cases he : u=t
  · have hv' : bitSum [1,s,s+2,l,p]%(2^n-1) =
        bitSum [u,cyclicNext n u,u,cyclicNext n u]%(2^n-1) := by simpa only [← he] using hv
    exact False.elim (high_direct_list_exclude n s l p (cyclicNext n u) hs hn hl hp hlp
      (cyclicNext_lt _ _ (by omega)) (hv'.trans (cyclic_edge_pair_equal n u (by omega) hu)))
  · by_cases ha : cyclicNext n u=t ∨ cyclicNext n t=u
    · exact False.elim (high_adjacent_product_exclude n s i j l p u t hs hn hi hi2 hj hl hp hlp hu ht rfl rfl ha hv)
    · have hshape := high_four_bit_shape n s l p u t hs hn hl hp hlp hu ht he
        (by omega) (by omega) hv
      exact high_four_bit_indices n s i j l p u t hs hn hi hi2 hj hl rfl rfl hshape

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.support_membership_transfer
#print axioms HackingMath.CoefficientBridge.three_in_two_edges
#print axioms HackingMath.CoefficientBridge.high_four_edges_shape
#print axioms HackingMath.CoefficientBridge.high_two_bit_shape
#print axioms HackingMath.CoefficientBridge.high_direct_list_exclude
#print axioms HackingMath.CoefficientBridge.high_four_bit_shape
#print axioms HackingMath.CoefficientBridge.next_three_ne
#print axioms HackingMath.CoefficientBridge.high_adjacent_product_exclude
#print axioms HackingMath.CoefficientBridge.high_product_list_isolation


/- Experiment 071: signed Laurent exponents to cyclic bit residues. -/
namespace HackingMath.CoefficientBridge

theorem pow2_wrap_witness (n a b : ℕ) (ha : a<n) (hb : b<n) :
    ∃ w : ℤ, (2:ℤ)^(a+b) = 2^((a+b)%n)+w*(2^n-1) := by
  rcases sum_index_mod_cases n a b ha hb with ⟨h,he⟩ | ⟨h,he⟩
  · exact ⟨0, by rw [he]; ring⟩
  · have hp : (2:ℤ)^(a+b) = 2^n * 2^(a+b-n) := by
      rw [← pow_add]
      congr 1
      omega
    refine ⟨2^(a+b-n), ?_⟩
    rw [he,hp]
    ring

theorem signed_difference_nat_residue (n x y : ℕ)
    (h : ∃ w : ℤ, (x:ℤ)-(y:ℤ)=w*((2:ℤ)^n-1)) :
    x%(2^n-1)=y%(2^n-1) := by
  obtain ⟨w,hw⟩ := h
  have hp : 0 < (2:ℕ)^n := pow_pos (by decide) _
  have hM : ((2^n-1:ℕ):ℤ) = (2:ℤ)^n-1 := by
    rw [Nat.cast_sub (show 1≤(2:ℕ)^n by omega)]
    push_cast <;> rfl
  have hm : Int.ModEq ((2:ℤ)^n-1) (x:ℤ) (y:ℤ) := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-w, ?_⟩
    linear_combination -hw
  change (x:ℤ)%((2:ℤ)^n-1) = (y:ℤ)%((2:ℤ)^n-1) at hm
  rw [← hM] at hm
  exact_mod_cast hm

theorem laurent_direct_to_bits (n s i j l : ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hi : 1 ≤ i) (hi2 : 2*i ≤ n)
    (hj : j < i) (hl : l<n) (k : ℤ)
    (h : ((2:ℤ)^i+1-3*2^j)*2^l = -5*2^s-2+k*(2^n-1)) :
    bitSum [1,s,s+2,l,(i+l)%n]%(2^n-1) =
      bitSum [(j+l)%n,cyclicNext n ((j+l)%n)]%(2^n-1) := by
  obtain ⟨wi,hiw⟩ := pow2_wrap_witness n i l (by omega) hl
  obtain ⟨wj,hjw⟩ := pow2_wrap_witness n j l (by omega) hl
  obtain ⟨wu,huw⟩ := pow2_wrap_witness n ((j+l)%n) 1
    (Nat.mod_lt _ (by omega)) (by omega)
  have he : ((2:ℤ)^i+1-3*2^j)*2^l =
      2^(i+l)+2^l-3*2^(j+l) := by rw [pow_add,pow_add]; ring
  have hs2 : (2:ℤ)^(s+2)=4*2^s := by rw [pow_add]; norm_num <;> ring
  rw [pow_succ] at huw
  rw [he,hiw,hjw] at h
  apply signed_difference_nat_residue
  refine ⟨k-wi+3*wj+wu, ?_⟩
  simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,cyclicNext]
  have hwrap : ((j+l)%n+1)%n = (j+l+1)%n := by
    calc
      _ = (((j+l)%n)%n+1%n)%n := Nat.add_mod _ _ _
      _ = _ := by rw [Nat.mod_mod, ← Nat.add_mod]
  rw [hwrap] at huw
  norm_num
  linear_combination h + huw + hs2

theorem laurent_product_to_bits (n s i j l t : ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hi : 1 ≤ i) (hi2 : 2*i ≤ n)
    (hj : j < i) (hl : l<n) (ht : t<n) (k : ℤ)
    (h : ((2:ℤ)^i+1-3*2^j)*2^l-3*2^t = -5*2^s-2+k*(2^n-1)) :
    bitSum [1,s,s+2,l,(i+l)%n]%(2^n-1) =
      bitSum [(j+l)%n,cyclicNext n ((j+l)%n),t,cyclicNext n t]%(2^n-1) := by
  obtain ⟨wi,hiw⟩ := pow2_wrap_witness n i l (by omega) hl
  obtain ⟨wj,hjw⟩ := pow2_wrap_witness n j l (by omega) hl
  obtain ⟨wu,huw⟩ := pow2_wrap_witness n ((j+l)%n) 1
    (Nat.mod_lt _ (by omega)) (by omega)
  obtain ⟨wt,htw⟩ := pow2_wrap_witness n t 1 ht (by omega)
  have he : ((2:ℤ)^i+1-3*2^j)*2^l =
      2^(i+l)+2^l-3*2^(j+l) := by rw [pow_add,pow_add]; ring
  have hs2 : (2:ℤ)^(s+2)=4*2^s := by rw [pow_add]; norm_num <;> ring
  rw [pow_succ] at huw htw
  rw [he,hiw,hjw] at h
  apply signed_difference_nat_residue
  refine ⟨k-wi+3*wj+wu+wt, ?_⟩
  simp only [bitSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,cyclicNext]
  have hwrap : ((j+l)%n+1)%n = (j+l+1)%n := by
    calc
      _ = (((j+l)%n)%n+1%n)%n := Nat.add_mod _ _ _
      _ = _ := by rw [Nat.mod_mod, ← Nat.add_mod]
  rw [hwrap] at huw
  norm_num
  linear_combination h + huw + htw + hs2

theorem high_laurent_direct_exclude (n s i j l : ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hi : 1 ≤ i) (hi2 : 2*i ≤ n)
    (hj : j < i) (hl : l<n) (k : ℤ)
    (h : ((2:ℤ)^i+1-3*2^j)*2^l = -5*2^s-2+k*(2^n-1)) : False := by
  have hp : (i+l)%n<n := Nat.mod_lt _ (by omega)
  have hu : (j+l)%n<n := Nat.mod_lt _ (by omega)
  have hc := sum_index_mod_cases n i l (by omega) hl
  have hne : l≠(i+l)%n := by omega
  exact high_direct_list_exclude n s l ((i+l)%n) ((j+l)%n)
    hs hn hl hp hne hu (laurent_direct_to_bits n s i j l hs hn hi hi2 hj hl k h)

theorem high_laurent_product_isolation (n s i j l t : ℕ)
    (hs : 4 ≤ s) (hn : 2*s ≤ n) (hi : 1 ≤ i) (hi2 : 2*i ≤ n)
    (hj : j < i) (hl : l<n) (ht : t<n) (k : ℤ)
    (h : ((2:ℤ)^i+1-3*2^j)*2^l-3*2^t = -5*2^s-2+k*(2^n-1)) :
    (i=s ∧ j=0 ∧ l=0 ∧ t=s+1) ∨
    (n=2*s ∧ i=s ∧ j=1 ∧ l=s ∧ t=0) := by
  exact high_product_list_isolation n s i j l t hs hn hi hi2 hj hl ht
    (laurent_product_to_bits n s i j l t hs hn hi hi2 hj hl ht k h)

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.pow2_wrap_witness
#print axioms HackingMath.CoefficientBridge.signed_difference_nat_residue
#print axioms HackingMath.CoefficientBridge.laurent_direct_to_bits
#print axioms HackingMath.CoefficientBridge.laurent_product_to_bits
#print axioms HackingMath.CoefficientBridge.high_laurent_direct_exclude
#print axioms HackingMath.CoefficientBridge.high_laurent_product_isolation


/- Experiment 076: finite-field coefficient extraction, independently
   of the arithmetic isolation lemmas. -/
namespace HackingMath.CoefficientBridge

section PolynomialExtraction

variable {K I : Type*} [Field K] [Fintype K]

noncomputable def residuePolynomial (S : Finset I) (e : I → ℕ)
    (w : I → K) : Polynomial K :=
  ∑ i ∈ S, Polynomial.monomial (e i) (w i)

theorem residuePolynomial_eval (S : Finset I) (e : I → ℕ)
    (w : I → K) (x : K) :
    (residuePolynomial S e w).eval x = ∑ i ∈ S, w i * x^(e i) := by
  classical
  simp only [residuePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

theorem residuePolynomial_coeff (S : Finset I) (e : I → ℕ)
    (w : I → K) (r : ℕ) :
    (residuePolynomial S e w).coeff r =
      ∑ i ∈ S.filter (fun i => e i = r), w i := by
  classical
  rw [residuePolynomial, Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : e i = r
  · simp [Polynomial.coeff_monomial, h]
  · simp [Polynomial.coeff_monomial, h, Ne.symm h]

theorem residuePolynomial_degree_bound (S : Finset I) (e : I → ℕ)
    (w : I → K) (B : ℕ) (hb : ∀ i ∈ S, e i ≤ B) :
    (residuePolynomial S e w).natDegree ≤ B := by
  classical
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro r hr
  rw [residuePolynomial_coeff]
  have he : S.filter (fun i => e i = r) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    intro h
    have hle := hb i h.1
    omega
  simp [he]

theorem polynomial_zero_on_nonzero (P : Polynomial K)
    (hdegree : P.natDegree < Fintype.card K - 1)
    (hvanish : ∀ x : K, x ≠ 0 → P.eval x = 0) : P = 0 := by
  classical
  by_contra hp
  let S : Finset K := Finset.univ.erase 0
  have hcard : S.card = Fintype.card K - 1 := by
    simp [S, Finset.card_erase_of_mem]
  have hS : ∀ x ∈ S, P.eval x = 0 := by
    intro x hx
    exact hvanish x (Finset.mem_erase.mp hx).1
  have hroots := P.roots_eq_of_natDegree_le_card_of_ne_zero hS
    (by omega) hp
  have hb := P.card_roots'
  rw [hroots] at hb
  have hbc : S.card ≤ P.natDegree := hb
  omega

theorem coefficient_fibers_zero (S : Finset I) (e : I → ℕ)
    (w : I → K) (B : ℕ) (hb : ∀ i ∈ S, e i ≤ B)
    (hB : B < Fintype.card K - 1)
    (hvanish : ∀ x : K, x ≠ 0 → ∑ i ∈ S, w i * x^(e i) = 0) :
    ∀ r : ℕ, ∑ i ∈ S.filter (fun i => e i = r), w i = 0 := by
  classical
  have hd := residuePolynomial_degree_bound S e w B hb
  have hz : residuePolynomial S e w = 0 := by
    apply polynomial_zero_on_nonzero _ (by omega)
    intro x hx
    rw [residuePolynomial_eval]
    exact hvanish x hx
  intro r
  rw [← residuePolynomial_coeff, hz]
  simp

theorem isolated_fiber_single_zero [DecidableEq I] (S : Finset I)
    (e : I → ℕ) (w : I → K) (B r : ℕ) (p : I)
    (hb : ∀ i ∈ S, e i ≤ B) (hB : B < Fintype.card K - 1)
    (hvanish : ∀ x : K, x ≠ 0 → ∑ i ∈ S, w i * x^(e i) = 0)
    (hiso : ∀ q, q ∈ S ∧ e q = r ↔ q = p) : w p = 0 := by
  have hz := coefficient_fibers_zero S e w B hb hB hvanish r
  have he := coeff_single S e w r p hiso
  change (∑ i ∈ S.filter (fun i => e i = r), w i) = w p at he
  exact he.symm.trans hz

theorem isolated_fiber_pair_zero [DecidableEq I] (S : Finset I)
    (e : I → ℕ) (w : I → K) (B r : ℕ) (p q : I) (hpq : p ≠ q)
    (hb : ∀ i ∈ S, e i ≤ B) (hB : B < Fintype.card K - 1)
    (hvanish : ∀ x : K, x ≠ 0 → ∑ i ∈ S, w i * x^(e i) = 0)
    (hiso : ∀ z, z ∈ S ∧ e z = r ↔ z = p ∨ z = q) :
    w p + w q = 0 := by
  have hz := coefficient_fibers_zero S e w B hb hB hvanish r
  have he := coeff_pair S e w r p q hpq hiso
  change (∑ i ∈ S.filter (fun i => e i = r), w i) = w p + w q at he
  exact he.symm.trans hz

end PolynomialExtraction
end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.residuePolynomial_eval
#print axioms HackingMath.CoefficientBridge.residuePolynomial_coeff
#print axioms HackingMath.CoefficientBridge.residuePolynomial_degree_bound
#print axioms HackingMath.CoefficientBridge.polynomial_zero_on_nonzero
#print axioms HackingMath.CoefficientBridge.coefficient_fibers_zero
#print axioms HackingMath.CoefficientBridge.isolated_fiber_single_zero
#print axioms HackingMath.CoefficientBridge.isolated_fiber_pair_zero


/- Experiment 079: signed exponent reduction, with a direct bridge from
   rational monomials to ordinary polynomial powers. -/
namespace HackingMath.CoefficientBridge
section SignedPower
variable {K : Type*} [Field K] [Fintype K]

def signedResidue (M : ℕ) (e : ℤ) : ℕ := (e % (M : ℤ)).toNat

theorem signedResidue_lt (M : ℕ) (hM : 0 < M) (e : ℤ) :
    signedResidue M e < M := by
  have hm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have h0 := Int.emod_nonneg e (ne_of_gt hm)
  have h1 := Int.emod_lt_of_pos e hm
  have hc : ((signedResidue M e : ℕ) : ℤ) = e % (M : ℤ) :=
    Int.toNat_of_nonneg h0
  exact_mod_cast (show ((signedResidue M e : ℕ) : ℤ) < (M : ℤ) by rw [hc]; exact h1)

theorem signedResidue_decompose (M : ℕ) (hM : 0 < M) (e : ℤ) :
    e = (signedResidue M e : ℤ) + (M : ℤ) * (e / (M : ℤ)) := by
  have hm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hc : ((signedResidue M e : ℕ) : ℤ) = e % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg e (ne_of_gt hm))
  rw [hc]
  exact (Int.emod_add_mul_ediv e (M : ℤ)).symm

theorem signed_power_reduce (a : K) (ha : a ≠ 0) (M : ℕ)
    (hM : 0 < M) (hperiod : a^M = 1) (e : ℤ) :
    a^e = a^(signedResidue M e) := by
  calc
    a^e = a^((signedResidue M e : ℤ) + (M : ℤ)*(e/(M : ℤ))) :=
      congrArg (fun d : ℤ => a^d) (signedResidue_decompose M hM e)
    _ = a^(signedResidue M e) := by
      rw [zpow_add₀ ha, zpow_mul, zpow_natCast, zpow_natCast, hperiod, one_zpow, mul_one]

theorem finite_field_signed_power_reduce (a : K) (ha : a ≠ 0) (e : ℤ)
    (hM : 0 < Fintype.card K - 1) :
    a^e = a^(signedResidue (Fintype.card K-1) e) := by
  exact signed_power_reduce a ha _ hM (FiniteField.pow_card_sub_one_eq_one a ha) e

theorem rational_term_to_signed (a w : K) (ha : a ≠ 0) (u v : ℕ) :
    w*a^u/a^v = w*a^((u:ℤ)-(v:ℤ)) := by
  rw [zpow_sub₀ ha, zpow_natCast, zpow_natCast, mul_div_assoc]

theorem rational_term_reduce (a w : K) (ha : a ≠ 0) (u v : ℕ)
    (hM : 0 < Fintype.card K - 1) :
    w*a^u/a^v = w*a^(signedResidue (Fintype.card K-1) ((u:ℤ)-(v:ℤ))) := by
  rw [rational_term_to_signed a w ha, finite_field_signed_power_reduce a ha _ hM]

/- A finite Laurent sum that vanishes on K* has zero grouped coefficients
   after reducing every exponent modulo the multiplicative order. -/
theorem signed_coefficient_fibers_zero_080 {I : Type*} (S : Finset I)
    (e : I → ℤ) (w : I → K) (hM : 0 < Fintype.card K-1)
    (hvanish : ∀ a : K, a ≠ 0 → ∑ i ∈ S, w i*a^(e i)=0) :
    ∀ r : ℕ, ∑ i ∈ S.filter (fun i => signedResidue (Fintype.card K-1) (e i)=r), w i=0 := by
  classical
  let M := Fintype.card K-1
  apply coefficient_fibers_zero S (fun i => signedResidue M (e i)) w (M-1)
  · intro i hi
    have h := signedResidue_lt M hM (e i)
    omega
  · omega
  · intro a ha
    simpa only [finite_field_signed_power_reduce a ha _ hM] using hvanish a ha

end SignedPower
end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.signedResidue_lt
#print axioms HackingMath.CoefficientBridge.signedResidue_decompose
#print axioms HackingMath.CoefficientBridge.signed_power_reduce
#print axioms HackingMath.CoefficientBridge.finite_field_signed_power_reduce
#print axioms HackingMath.CoefficientBridge.rational_term_to_signed
#print axioms HackingMath.CoefficientBridge.rational_term_reduce
#print axioms HackingMath.CoefficientBridge.signed_coefficient_fibers_zero_080


/- Milestone 1: eliminate all high-gap coefficients of the explicit
   signed Laurent expansion. Tag t=n denotes a direct term; t<n
   denotes a product term. These are actual weights, not assumed
   coefficient-isolation premises. The remaining connection to the
   nested trace expression is deliberately kept explicit. -/
namespace HackingMath.CoefficientBridge

abbrev GapIndex := ℕ × ℕ × ℕ × ℕ

def gapIndices (n : ℕ) : Finset GapIndex :=
  ((Finset.Icc 1 (n/2)) ×ˢ
    ((Finset.range n) ×ˢ ((Finset.range n) ×ˢ (Finset.range (n+1))))).filter
      (fun p => p.2.1 < p.1)

def gapExponent (n : ℕ) (p : GapIndex) : ℤ :=
  ((2:ℤ)^p.1+1-3*2^p.2.1)*2^p.2.2.1 -
    (if p.2.2.2 = n then 0 else 3*2^p.2.2.2)

def gapWeight {K : Type*} [Field K] (n : ℕ) (c : ℕ → K)
    (k : K) (p : GapIndex) : K :=
  (c p.1*k^(2^p.2.1))^(2^p.2.2.1) *
    (if p.2.2.2 = n then 1 else k^(2^p.2.2.2))

set_option maxHeartbeats 2000000 in
theorem high_gap_elimination {K : Type*} [Field K] [Fintype K]
    (n : ℕ) (hcard : Fintype.card K = 2^n)
    (c : ℕ → K) (k : K) (hk : k ≠ 0)
    (hvanish : ∀ a : K, a ≠ 0 →
      ∑ p ∈ gapIndices n, gapWeight n c k p * a^(gapExponent n p) = 0) :
    ∀ s : ℕ, 4 ≤ s → 2*s ≤ n →
      (2*s < n → c s = 0) ∧
      (n = 2*s → c s+c s^(2^s) = 0) := by
  classical
  intro s hs hn
  let M : ℕ := 2^n-1
  let E : ℤ := -5*2^s-2
  let p : GapIndex := (s,0,0,s+1)
  let q : GapIndex := (s,1,s,0)
  have hpow : 2 ≤ (2:ℕ)^n := by
    have h := pow2_mono 1 n (by omega)
    simpa using h
  have hM : 0 < M := by dsimp [M]; omega
  have hcast : (M:ℤ) = (2:ℤ)^n-1 := by
    dsimp [M]
    rw [Nat.cast_sub (by omega : 1 ≤ (2:ℕ)^n)]
    push_cast <;> rfl
  have hmem (i j l t : ℕ) :
      (i,j,l,t) ∈ gapIndices n ↔
        1 ≤ i ∧ i ≤ n/2 ∧ j < n ∧ l < n ∧ t < n+1 ∧ j < i := by
    simp [gapIndices, Finset.mem_product, and_assoc]
  have hres (e : ℤ) :
      signedResidue M e = signedResidue M E ↔
        ∃ z : ℤ, e = E+z*((2:ℤ)^n-1) := by
    constructor
    · intro he
      have h1 := signedResidue_decompose M hM e
      have h2 := signedResidue_decompose M hM E
      rw [he] at h1
      refine ⟨e/(M:ℤ)-E/(M:ℤ),?_⟩
      rw [← hcast]
      linear_combination h1-h2
    · rintro ⟨z,hz⟩
      have hmod : Int.ModEq (M:ℤ) e E := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-z,?_⟩
        rw [hcast]
        linear_combination -hz
      exact congrArg Int.toNat hmod
  have hiso (x : GapIndex) :
      x ∈ gapIndices n ∧ signedResidue M (gapExponent n x) = signedResidue M E
        ↔ x = p ∨ (n=2*s ∧ x=q) := by
    constructor
    · rintro ⟨hm,he⟩
      rcases x with ⟨i,j,l,t⟩
      obtain ⟨hi,hi',hj',hl,ht,hj⟩ := (hmem i j l t).mp hm
      have hi2 : 2*i ≤ n := by omega
      obtain ⟨z,hz⟩ := (hres _).mp he
      by_cases ht' : t=n
      · have hz' : ((2:ℤ)^i+1-3*2^j)*2^l =
            -5*2^s-2+z*((2:ℤ)^n-1) := by
          simpa [gapExponent,ht',E] using hz
        exact False.elim (high_laurent_direct_exclude n s i j l hs hn hi hi2 hj hl z hz')
      · have hz' : ((2:ℤ)^i+1-3*2^j)*2^l-3*2^t =
            -5*2^s-2+z*((2:ℤ)^n-1) := by
          simpa [gapExponent,ht',E] using hz
        rcases high_laurent_product_isolation n s i j l t hs hn hi hi2 hj hl
          (by omega) z hz' with h | h
        · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
          exact Or.inl rfl
        · obtain ⟨hn',rfl,rfl,rfl,rfl⟩ := h
          exact Or.inr ⟨hn',rfl⟩
    · rintro (rfl | ⟨hn',rfl⟩)
      · constructor
        · exact (hmem s 0 0 (s+1)).mpr (by omega)
        · apply (hres _).mpr
          refine ⟨0,?_⟩
          simpa [p,gapExponent,E,show s+1 ≠ n by omega] using
            high_product_expected_ordinary s
      · constructor
        · exact (hmem s 1 s 0).mpr (by omega)
        · apply (hres _).mpr
          refine ⟨1,?_⟩
          simpa [q,gapExponent,E,hn',show (0:ℕ) ≠ 2*s by omega] using
            high_product_expected_midpoint s
  have hz := signed_coefficient_fibers_zero_080 (gapIndices n)
    (gapExponent n) (gapWeight n c k) (by rw [hcard]; exact hM)
    hvanish (signedResidue M E)
  rw [hcard] at hz
  change (∑ x ∈ (gapIndices n).filter
    (fun x => signedResidue M (gapExponent n x)=signedResidue M E),
    gapWeight n c k x) = 0 at hz
  have hpw : gapWeight n c k p = k^(1+2^(s+1))*c s := by
    simp [gapWeight,p,show s+1 ≠ n by omega,pow_add] <;> ring
  have hkp : (k^2)^(2^s) = k^(2^(s+1)) := by
    rw [← pow_mul,pow_succ,Nat.mul_comm 2 (2^s)]
  have hqw : gapWeight n c k q = k^(1+2^(s+1))*c s^(2^s) := by
    simp [gapWeight,q,show (0:ℕ) ≠ n by omega,mul_pow,hkp,pow_add] <;> ring
  have hpq : p ≠ q := by
    intro h
    have hh := congrArg (fun x : GapIndex => x.2.1) h
    simp [p,q] at hh
  constructor
  · intro hstrict
    have hf : (gapIndices n).filter
        (fun x => signedResidue M (gapExponent n x)=signedResidue M E) = {p} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_singleton,hiso]
      simp [show n ≠ 2*s by omega]
    rw [hf,Finset.sum_singleton,hpw] at hz
    exact high_gap_zero k (c s) _ hk hz
  · intro hmid
    have hf : (gapIndices n).filter
        (fun x => signedResidue M (gapExponent n x)=signedResidue M E) = {p,q} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      rw [hiso x]
      simp only [hmid, true_and]
    rw [hf,Finset.sum_insert (by simpa using hpq),Finset.sum_singleton,hpw,hqw,
      ← mul_add] at hz
    exact midpoint_relative_trace_zero k (c s) s _ hk hz

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.high_gap_elimination


/- Milestone 1 closure: connect the explicit index expansion to the
   singular polar constraint, with no assumed Laurent vanishing. -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 3000000 in
theorem gap_laurent_vanishing_from_polar {K : Type*} [Field K]
    [Fintype K] [CharP K 2]
    (n : ℕ) (hn : 0 < n) (hcard : Fintype.card K = 2^n)
    (c : ℕ → K) (k : K) (hk : k ≠ 0)
    (hpolar : ∀ a b : K, a*b*(a+b)=k →
      (∑ i ∈ Finset.Icc 1 (n/2),
        traceF n (c i*(a^(2^i)*b+a*b^(2^i)))) = 0) :
    ∀ a : K, a ≠ 0 →
      ∑ p ∈ gapIndices n, gapWeight n c k p*a^(gapExponent n p) = 0 := by
  classical
  intro a ha
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  let F (i j l t : ℕ) : K :=
    gapWeight n c k (i,j,l,t)*a^(gapExponent n (i,j,l,t))
  let G (t i j l : ℕ) : K := (k/a^3)^(2^t)*gapTerm_078 c k a i j l
  have hbase (i j l : ℕ) :
      ((2:ℤ)^i+1-3*2^j)*2^l =
        (((2^i+1)*2^l : ℕ):ℤ)-((3*2^j*2^l : ℕ):ℤ) := by
    push_cast
    ring
  have hdirect (i j l : ℕ) : F i j l n = gapTerm_078 c k a i j l := by
    simp only [F,gapWeight,gapExponent,if_pos rfl,if_true,mul_one,sub_zero,gapTerm_078]
    rw [hbase, ← rational_term_to_signed a _ ha]
  have hprod (i j l t : ℕ) (ht : t < n) : F i j l t = G t i j l := by
    have hcast : (3:ℤ)*2^t = ((3*2^t : ℕ):ℤ) := by push_cast; ring
    simp only [F,G,gapWeight,gapExponent,if_neg (ne_of_lt ht),gapTerm_078]
    rw [hbase,hcast,zpow_sub₀ ha,zpow_natCast,div_pow,← pow_mul,
      rational_term_to_signed a _ ha]
    field_simp [ha] <;> ring
  have hflat :
      (∑ p ∈ gapIndices n, gapWeight n c k p*a^(gapExponent n p)) =
        ∑ i ∈ Finset.Icc 1 (n/2), ∑ j ∈ Finset.range i,
          ∑ l ∈ Finset.range n, ∑ t ∈ Finset.range (n+1), F i j l t := by
    simp only [gapIndices,Finset.sum_filter,Finset.sum_product,F]
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n := by
      have h := (Finset.mem_Icc.mp hi).2
      omega
    have hfilter : (Finset.range n).filter (fun j => j < i) = Finset.range i := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [← hfilter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hj' : j < i <;> simp [hj']
  have hsplit (i j l : ℕ) :
      (∑ t ∈ Finset.range (n+1), F i j l t) =
        gapTerm_078 c k a i j l + ∑ t ∈ Finset.range n, G t i j l := by
    rw [Finset.sum_range_succ,hdirect,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    exact hprod i j l t (Finset.mem_range.mp ht)
  have hd :
      (∑ i ∈ Finset.Icc 1 (n/2), ∑ j ∈ Finset.range i,
        ∑ l ∈ Finset.range n, gapTerm_078 c k a i j l) =
      ∑ i ∈ Finset.Icc 1 (n/2), ∑ l ∈ Finset.range n,
        ∑ j ∈ Finset.range i, gapTerm_078 c k a i j l := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.sum_comm
  have hp :
      (∑ i ∈ Finset.Icc 1 (n/2), ∑ j ∈ Finset.range i,
        ∑ l ∈ Finset.range n, ∑ t ∈ Finset.range n, G t i j l) =
      ∑ t ∈ Finset.range n, ∑ i ∈ Finset.Icc 1 (n/2),
        ∑ l ∈ Finset.range n, ∑ j ∈ Finset.range i, G t i j l := by
    calc
      _ = ∑ i ∈ Finset.Icc 1 (n/2), ∑ t ∈ Finset.range n,
          ∑ j ∈ Finset.range i, ∑ l ∈ Finset.range n, G t i j l := by
        apply Finset.sum_congr rfl
        intro i hi
        calc
          _ = ∑ j ∈ Finset.range i, ∑ t ∈ Finset.range n,
              ∑ l ∈ Finset.range n, G t i j l := by
            apply Finset.sum_congr rfl
            intro j hj
            exact Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ = ∑ t ∈ Finset.range n, ∑ i ∈ Finset.Icc 1 (n/2),
          ∑ j ∈ Finset.range i, ∑ l ∈ Finset.range n, G t i j l :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t ht
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
  rw [hflat]
  simp only [hsplit,Finset.sum_add_distrib]
  rw [hd,hp]
  have he := gapTraceProduct_expand_078 h2 n c k a
  change (1+traceF n (k/a^3))*gapTraceD_078 n c k a =
      (∑ i ∈ Finset.Icc 1 (n/2), ∑ l ∈ Finset.range n, ∑ j ∈ Finset.range i,
        gapTerm_078 c k a i j l) +
      ∑ t ∈ Finset.range n, ∑ i ∈ Finset.Icc 1 (n/2),
        ∑ l ∈ Finset.range n, ∑ j ∈ Finset.range i, G t i j l at he
  rw [← he]
  exact gapTraceProduct_zero_080 n hn hcard c k hk hpolar a ha

theorem high_gap_elimination_from_polar {K : Type*} [Field K]
    [Fintype K] [CharP K 2]
    (n : ℕ) (hn : 0 < n) (hcard : Fintype.card K = 2^n)
    (c : ℕ → K) (k : K) (hk : k ≠ 0)
    (hpolar : ∀ a b : K, a*b*(a+b)=k →
      (∑ i ∈ Finset.Icc 1 (n/2),
        traceF n (c i*(a^(2^i)*b+a*b^(2^i)))) = 0) :
    ∀ s : ℕ, 4 ≤ s → 2*s ≤ n →
      (2*s < n → c s = 0) ∧
      (n = 2*s → c s+c s^(2^s) = 0) := by
  exact high_gap_elimination n hcard c k hk
    (gap_laurent_vanishing_from_polar n hn hcard c k hk hpolar)


/- Milestone 2: on a normalized three-gap representation, eliminate
   c₂ using the unique coefficient at exponent -46.  The normalization
   premise is explicit until the midpoint contribution is discharged. -/
set_option maxHeartbeats 3000000 in
theorem gap_two_elimination_from_polar {K : Type*} [Field K]
    [Fintype K] [CharP K 2]
    (n : ℕ) (hn : 7 ≤ n) (hcard : Fintype.card K = 2^n)
    (c : ℕ → K) (k : K) (hk : k ≠ 0)
    (hhigh : ∀ i : ℕ, 3 < i → c i = 0)
    (hpolar : ∀ a b : K, a*b*(a+b)=k →
      (∑ i ∈ Finset.Icc 1 (n/2),
        traceF n (c i*(a^(2^i)*b+a*b^(2^i)))) = 0) :
    c 2 = 0 := by
  classical
  let M : ℕ := 2^n-1
  let S := (gapIndices n).filter (fun p => p.1 ≤ 3)
  let E : ℤ := -46
  let p : GapIndex := (2,0,0,4)
  have hpow : 2 ≤ (2:ℕ)^n := by
    have h := pow2_mono 1 n (by omega)
    simpa using h
  have hM : 0 < M := by dsimp [M]; omega
  have hcast : (M:ℤ) = (2:ℤ)^n-1 := by
    dsimp [M]
    rw [Nat.cast_sub (by omega : 1 ≤ (2:ℕ)^n)]
    push_cast <;> rfl
  have hvanish := gap_laurent_vanishing_from_polar n (by omega) hcard c k hk hpolar
  have hv : ∀ x : K, x ≠ 0 →
      ∑ z ∈ S, gapWeight n c k z*x^(gapExponent n z) = 0 := by
    intro x hx
    have he := hvanish x hx
    dsimp only [S]
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro z hz
    by_cases h : z.1 ≤ 3
    · simp [h]
    · simp [h,gapWeight,hhigh z.1 (by omega),pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)]
  have hres (e : ℤ) :
      signedResidue M e = signedResidue M E ↔
        ∃ z : ℤ, e = E+z*((2:ℤ)^n-1) := by
    constructor
    · intro he
      have h1 := signedResidue_decompose M hM e
      have h2 := signedResidue_decompose M hM E
      rw [he] at h1
      refine ⟨e/(M:ℤ)-E/(M:ℤ),?_⟩
      rw [← hcast]
      linear_combination h1-h2
    · rintro ⟨z,hz⟩
      have hmod : Int.ModEq (M:ℤ) e E := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-z,?_⟩
        rw [hcast]
        linear_combination -hz
      exact congrArg Int.toNat hmod
  have hiso (x : GapIndex) :
      x ∈ S ∧ signedResidue M (gapExponent n x) = signedResidue M E ↔ x=p := by
    constructor
    · rintro ⟨hm,he⟩
      rcases x with ⟨i,j,l,t⟩
      have hm' : 1 ≤ i ∧ i ≤ n/2 ∧ j < n ∧ l < n ∧ t < n+1 ∧ j < i ∧ i ≤ 3 := by
        simpa [S,gapIndices,Finset.mem_product,and_assoc] using hm
      obtain ⟨hi,hi',hj',hl,ht,hj,hi3⟩ := hm'
      obtain ⟨z,hz⟩ := (hres _).mp he
      let v : ℤ := if t=n then 0 else 3
      let u : ℕ := if t=n then 0 else t
      have hu : u<n := by dsimp [u]; split <;> omega
      have hv' : v=0 ∨ v=3 := by dsimp [v]; split <;> simp
      have hz' : 46+((2:ℤ)^i+1-3*2^j)*2^l-v*2^u=z*((2:ℤ)^n-1) := by
        have he' : (if t=n then (0:ℤ) else 3*2^t)=v*2^u := by
          dsimp [v,u]; split <;> simp_all
        simp only [gapExponent,E,he'] at hz
        linear_combination hz
      have hij : (i=1 ∧ j=0) ∨ (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) ∨
          (i=3 ∧ j=0) ∨ (i=3 ∧ j=1) ∨ (i=3 ∧ j=2) := by omega
      obtain ⟨w,hw⟩ := pow2_wrap_witness n l 1 hl (by omega)
      have hshift : (2:ℤ)*2^l=2^((l+1)%n)+w*((2:ℤ)^n-1) := by
        rw [pow_add] at hw
        norm_num at hw
        linear_combination hw
      have hr : (l+1)%n<n := Nat.mod_lt _ (by omega)
      rcases hij with h | h | h | h | h | h
      · obtain ⟨rfl,rfl⟩ := h
        norm_num at hz'
        have hbad := low46_all_collisions n l u 0 v z hn hl hu (by decide) hv' (by simpa using hz')
        omega
      · obtain ⟨rfl,rfl⟩ := h
        norm_num at hz'
        have hnew : 46+1*(2:ℤ)^((l+1)%n)-v*2^u=(z-w)*((2:ℤ)^n-1) := by
          linear_combination hz'-hshift
        obtain ⟨_,hv3,hr1,hu4,_⟩ := low46_all_collisions n ((l+1)%n) u 1 v (z-w)
          hn hr hu (by decide) hv' hnew
        have ht' : t≠n := by intro he; simp [v,he] at hv3
        have ht4 : t=4 := by simpa [u,ht'] using hu4
        have hl0 : l=0 := by
          rcases sum_index_mod_cases n l 1 hl (by omega) with h | h <;> omega
        simp [p,hl0,ht4]
      · obtain ⟨rfl,rfl⟩ := h
        norm_num at hz'
        have hbad := low46_all_collisions n l u (-1) v z hn hl hu (by decide) hv' (by simpa using hz')
        omega
      · obtain ⟨rfl,rfl⟩ := h
        norm_num at hz'
        have hnew : 46+3*(2:ℤ)^((l+1)%n)-v*2^u=(z-3*w)*((2:ℤ)^n-1) := by
          linear_combination hz'-3*hshift
        have hbad := low46_all_collisions n ((l+1)%n) u 3 v (z-3*w)
          hn hr hu (by decide) hv' hnew
        omega
      · obtain ⟨rfl,rfl⟩ := h
        norm_num at hz'
        have hbad := low46_all_collisions n l u 3 v z hn hl hu (by decide) hv' (by simpa using hz')
        omega
      · obtain ⟨rfl,rfl⟩ := h
        norm_num at hz'
        have hbad := low46_all_collisions n l u (-3) v z hn hl hu (by decide) hv' (by simpa using hz')
        omega
    · rintro rfl
      constructor
      · simp [S,p,gapIndices,Finset.mem_product]
        omega
      · apply (hres _).mpr
        refine ⟨0,?_⟩
        norm_num [p,gapExponent,E,show (4:ℕ) ≠ n by omega]
  have hz := signed_coefficient_fibers_zero_080 S (gapExponent n)
    (gapWeight n c k) (by rw [hcard]; exact hM) hv (signedResidue M E)
  rw [hcard] at hz
  change (∑ x ∈ S.filter (fun x => signedResidue M (gapExponent n x)=signedResidue M E),
    gapWeight n c k x)=0 at hz
  have hf : S.filter (fun x => signedResidue M (gapExponent n x)=signedResidue M E) = {p} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_singleton,hiso]
  rw [hf,Finset.sum_singleton] at hz
  have hp : gapWeight n c k p = k^17*c 2 := by
    norm_num [gapWeight,p,show (4:ℕ) ≠ n by omega] <;> ring
  rw [hp] at hz
  exact high_gap_zero k (c 2) 17 hk hz

set_option maxHeartbeats 3000000 in
theorem gap_three_classification_from_polar {K : Type*} [Field K]
    [Fintype K] [CharP K 2]
    (n : ℕ) (hn : 7 ≤ n) (hcard : Fintype.card K = 2^n)
    (c : ℕ → K) (k : K) (hk : k ≠ 0)
    (hhigh : ∀ i : ℕ, 3 < i → c i = 0)
    (hpolar : ∀ a b : K, a*b*(a+b)=k →
      (∑ i ∈ Finset.Icc 1 (n/2),
        traceF n (c i*(a^(2^i)*b+a*b^(2^i)))) = 0) :
    c 3 = 0 ∨ c 3 = (k⁻¹)^3 := by
  classical
  let M : ℕ := 2^n-1
  have hc2 := gap_two_elimination_from_polar n hn hcard c k hk hhigh hpolar
  let S := (gapIndices n).filter (fun p => p.1 ≤ 3 ∧ p.1 ≠ 2)
  let E : ℤ := -21
  let p : GapIndex := (3,0,n-1,3)
  let q : GapIndex := (3,1,0,3)
  have hpow : 2 ≤ (2:ℕ)^n := by
    have h := pow2_mono 1 n (by omega)
    simpa using h
  have hM : 0 < M := by dsimp [M]; omega
  have hcast : (M:ℤ) = (2:ℤ)^n-1 := by
    dsimp [M]
    rw [Nat.cast_sub (by omega : 1 ≤ (2:ℕ)^n)]
    push_cast <;> rfl
  have hvanish := gap_laurent_vanishing_from_polar n (by omega) hcard c k hk hpolar
  have hv : ∀ x : K, x ≠ 0 →
      ∑ z ∈ S, gapWeight n c k z*x^(gapExponent n z) = 0 := by
    intro x hx
    have he := hvanish x hx
    dsimp only [S]
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro z hz
    by_cases h : z.1 ≤ 3 ∧ z.1 ≠ 2
    · simp [h]
    · have hc : c z.1 = 0 := by
        by_cases hz2 : z.1=2
        · rw [hz2]; exact hc2
        · exact hhigh z.1 (by omega)
      simp [h,gapWeight,hc,pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)]
  have hres (e : ℤ) :
      signedResidue M e = signedResidue M E ↔
        ∃ z : ℤ, e = E+z*((2:ℤ)^n-1) := by
    constructor
    · intro he
      have h1 := signedResidue_decompose M hM e
      have h2 := signedResidue_decompose M hM E
      rw [he] at h1
      refine ⟨e/(M:ℤ)-E/(M:ℤ),?_⟩
      rw [← hcast]
      linear_combination h1-h2
    · rintro ⟨z,hz⟩
      have hmod : Int.ModEq (M:ℤ) e E := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-z,?_⟩
        rw [hcast]
        linear_combination -hz
      exact congrArg Int.toNat hmod
  have hiso (x : GapIndex) :
      x ∈ S ∧ signedResidue M (gapExponent n x) = signedResidue M E ↔ x=p ∨ x=q := by
    constructor
    · rintro ⟨hm,he⟩
      rcases x with ⟨i,j,l,t⟩
      have hm' : 1 ≤ i ∧ i ≤ n/2 ∧ j < n ∧ l < n ∧ t < n+1 ∧ j < i ∧ i ≤ 3 ∧ i≠2 := by
        simpa [S,gapIndices,Finset.mem_product,and_assoc] using hm
      obtain ⟨hi,hi',hj',hl,ht,hj,hi3,hi2⟩ := hm'
      obtain ⟨z,hz⟩ := (hres _).mp he
      let v : ℤ := if t=n then 0 else 3
      let u : ℕ := if t=n then 0 else t
      have hu : u<n := by dsimp [u]; split <;> omega
      have hv' : v=0 ∨ v=3 := by dsimp [v]; split <;> simp
      have hz' : 21+((2:ℤ)^i+1-3*2^j)*2^l-v*2^u=z*((2:ℤ)^n-1) := by
        have he' : (if t=n then (0:ℤ) else 3*2^t)=v*2^u := by
          dsimp [v,u]; split <;> simp_all
        simp only [gapExponent,E,he'] at hz
        linear_combination hz
      have hij : (i=1 ∧ j=0) ∨ (i=3 ∧ j=0) ∨ (i=3 ∧ j=1) ∨ (i=3 ∧ j=2) := by omega
      obtain ⟨w,hw⟩ := pow2_wrap_witness n l 1 hl (by omega)
      have hshift : (2:ℤ)*2^l=2^((l+1)%n)+w*((2:ℤ)^n-1) := by
        rw [pow_add] at hw
        norm_num at hw
        linear_combination hw
      have hr : (l+1)%n<n := Nat.mod_lt _ (by omega)
      rcases hij with h | h | h | h
      · obtain ⟨rfl,rfl⟩ := h
        norm_num at hz'
        have hbad := low21_all_collisions n l u 0 v z hn hl hu (by decide) hv' (by simpa using hz')
        omega
      · obtain ⟨rfl,rfl⟩ := h
        norm_num at hz'
        have hnew : 21+3*(2:ℤ)^((l+1)%n)-v*2^u=(z-3*w)*((2:ℤ)^n-1) := by
          linear_combination hz'-3*hshift
        obtain ⟨_,hv3,hr0,hu3,_⟩ := low21_all_collisions n ((l+1)%n) u 3 v (z-3*w)
          hn hr hu (by decide) hv' hnew
        have ht' : t≠n := by intro he; simp [v,he] at hv3
        have ht3 : t=3 := by simpa [u,ht'] using hu3
        have hll : l=n-1 := by
          rcases sum_index_mod_cases n l 1 hl (by omega) with h | h <;> omega
        exact Or.inl (by simp [p,hll,ht3])
      · obtain ⟨rfl,rfl⟩ := h
        norm_num at hz'
        obtain ⟨_,hv3,hl0,hu3,_⟩ := low21_all_collisions n l u 3 v z hn hl hu
          (by decide) hv' (by simpa using hz')
        have ht' : t≠n := by intro he; simp [v,he] at hv3
        have ht3 : t=3 := by simpa [u,ht'] using hu3
        exact Or.inr (by simp [q,hl0,ht3])
      · obtain ⟨rfl,rfl⟩ := h
        norm_num at hz'
        have hbad := low21_all_collisions n l u (-3) v z hn hl hu (by decide) hv' (by simpa using hz')
        omega
    · rintro (rfl | rfl)
      · constructor
        · simp [S,p,gapIndices,Finset.mem_product] <;> omega
        · apply (hres _).mpr
          refine ⟨3,?_⟩
          have hpow' : (2:ℤ)^n=2*2^(n-1) := by
            conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
            ring
          simp [p,gapExponent,E,show (3:ℕ) ≠ n by omega]
          linear_combination -3*hpow'
      · constructor
        · simp [S,q,gapIndices,Finset.mem_product] <;> omega
        · apply (hres _).mpr
          refine ⟨0,?_⟩
          norm_num [q,gapExponent,E,show (3:ℕ) ≠ n by omega]
  have hz := signed_coefficient_fibers_zero_080 S (gapExponent n)
    (gapWeight n c k) (by rw [hcard]; exact hM) hv (signedResidue M E)
  rw [hcard] at hz
  change (∑ x ∈ S.filter (fun x => signedResidue M (gapExponent n x)=signedResidue M E),
    gapWeight n c k x)=0 at hz
  have hf : S.filter (fun x => signedResidue M (gapExponent n x)=signedResidue M E) = {p,q} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,hiso]
  have hpq : p≠q := by
    intro he
    have he' := congrArg (fun x : GapIndex => x.2.1) he
    simp [p,q] at he'
  have hp : gapWeight n c k p = (c 3*k)^(2^(n-1))*k^8 := by
    norm_num [gapWeight,p,show (3:ℕ) ≠ n by omega]
  have hq : gapWeight n c k q = (c 3*k^2)*k^8 := by
    norm_num [gapWeight,q,show (3:ℕ) ≠ n by omega]
  rw [hf,Finset.sum_insert (by simpa using hpq),Finset.sum_singleton,hp,hq,← add_mul] at hz
  have he := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hk)
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hsame : (c 3*k)^(2^(n-1)) = c 3*k^2 := by
    linear_combination he - (c 3*k^2)*h2
  have hs := congrArg (fun x : K => x^2) hsame
  rw [← pow_mul,show (2:ℕ)^(n-1)*2=2^n by
    rw [← pow_succ,show n-1+1=n by omega],← hcard,FiniteField.pow_card] at hs
  exact gap_three_values k (c 3) hk hs


end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.high_gap_elimination_from_polar
#print axioms HackingMath.CoefficientBridge.gap_laurent_vanishing_from_polar
#print axioms HackingMath.CoefficientBridge.gap_two_elimination_from_polar

#print axioms HackingMath.CoefficientBridge.gap_three_classification_from_polar


/- Milestone 2: remove the high gaps, including the even midpoint,
   without assuming a normalized coefficient representation. -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 3000000 in
theorem low_gap_normalization_from_polar {K : Type*} [Field K]
    [Fintype K] [CharP K 2]
    (n : ℕ) (hn : 7 ≤ n) (hcard : Fintype.card K = 2^n)
    (c : ℕ → K) (k : K) (hk : k ≠ 0)
    (hpolar : ∀ a b : K, a*b*(a+b)=k →
      (∑ i ∈ Finset.Icc 1 (n/2),
        traceF n (c i*(a^(2^i)*b+a*b^(2^i)))) = 0) :
    ∃ d : ℕ → K,
      (∀ i, 3 < i → d i = 0) ∧
      (∀ i, i ≤ 3 → d i = c i) ∧
      d 2 = 0 ∧ (d 3 = 0 ∨ d 3 = (k⁻¹)^3) ∧
      (∀ x : K, (∑ i ∈ Finset.Icc 1 (n/2), traceF n (c i*x^(2^i+1))) =
        ∑ i ∈ Finset.Icc 1 (n/2), traceF n (d i*x^(2^i+1))) ∧
      (∀ a b : K, a*b*(a+b)=k →
        (∑ i ∈ Finset.Icc 1 (n/2),
          traceF n (d i*(a^(2^i)*b+a*b^(2^i)))) = 0) := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hperiod (x : K) : x^(2^n)=x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have hh := high_gap_elimination_from_polar n (by omega) hcard c k hk hpolar
  let d (i : ℕ) : K := if i ≤ 3 then c i else 0
  have dhigh (i : ℕ) (hi : 3 < i) : d i = 0 := by simp [d,show ¬ i ≤ 3 by omega]
  have dlow (i : ℕ) (hi : i ≤ 3) : d i = c i := by simp [d,hi]
  have htrace0 : traceF n (0:K)=0 := by
    simp [traceF,pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)]
  have hmidTrace (i : ℕ) (he : n=2*i) (z : K) (hz : z^(2^i)=z) :
      traceF n z=0 := by
    have he' : n=i+i := by omega
    have hsum : (∑ j ∈ Finset.range i, z^(2^(i+j))) =
        ∑ j ∈ Finset.range i, z^(2^j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_add, pow_mul, hz]
    simp only [traceF,he',Finset.sum_range_add,hsum]
    linear_combination (∑ j ∈ Finset.range i, z^(2^j))*h2
  have hmon (x : K) :
      (∑ i ∈ Finset.Icc 1 (n/2), traceF n (c i*x^(2^i+1))) =
      ∑ i ∈ Finset.Icc 1 (n/2), traceF n (d i*x^(2^i+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hib := (Finset.mem_Icc.mp hi).2
    by_cases hsmall : i ≤ 3
    · rw [dlow i hsmall]
    · rw [dhigh i (by omega),zero_mul,htrace0]
      obtain ⟨hc,hm⟩ := hh i (by omega) (by omega)
      by_cases hstrict : 2*i < n
      · rw [hc hstrict,zero_mul,htrace0]
      · have he : n=2*i := by omega
        have hcfix : (c i)^(2^i)=c i := by
          linear_combination hm he - c i*h2
        have hxfix : (x^(2^i))^(2^i)=x := by
          rw [← pow_mul, ← pow_add, ← (show n=i+i by omega)]
          exact hperiod x
        apply hmidTrace i he
        rw [mul_pow,hcfix]
        simp only [pow_add,pow_one,mul_pow,hxfix]
        ring
  have hpol : ∀ a b : K, a*b*(a+b)=k →
        (∑ i ∈ Finset.Icc 1 (n/2),
          traceF n (d i*(a^(2^i)*b+a*b^(2^i)))) = 0 := by
    intro a b hab
    rw [← hpolar a b hab]
    apply Finset.sum_congr rfl
    intro i hi
    have hib := (Finset.mem_Icc.mp hi).2
    by_cases hsmall : i ≤ 3
    · rw [dlow i hsmall]
    · rw [dhigh i (by omega),zero_mul,htrace0]
      symm
      obtain ⟨hc,hm⟩ := hh i (by omega) (by omega)
      by_cases hstrict : 2*i < n
      · rw [hc hstrict,zero_mul,htrace0]
      · have he : n=2*i := by omega
        have hcfix : (c i)^(2^i)=c i := by
          linear_combination hm he - c i*h2
        have hxfix (x : K) : (x^(2^i))^(2^i)=x := by
          rw [← pow_mul, ← pow_add, ← (show n=i+i by omega)]
          exact hperiod x
        apply hmidTrace i he
        rw [mul_pow,hcfix,pow_two_pow_add h2,mul_pow,mul_pow,hxfix a,hxfix b]
        ring
  exact ⟨d,dhigh,dlow,gap_two_elimination_from_polar n hn hcard d k hk dhigh hpol,
    gap_three_classification_from_polar n hn hcard d k hk dhigh hpol,hmon,hpol⟩

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.low_gap_normalization_from_polar


/- Milestone 2 endpoint: the singular polar constraint implies the
   two-term trace form, including the trace restriction on the cubic
   coefficient. Singular-pair existence is proved locally, not assumed. -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 4000000 in
theorem low_gap_classification_from_polar {K : Type*} [Field K]
    [Fintype K] [CharP K 2]
    (n : ℕ) (hn : 7 ≤ n) (hcard : Fintype.card K = 2^n)
    (c : ℕ → K) (k : K) (hk : k ≠ 0)
    (hpolar : ∀ a b : K, a*b*(a+b)=k →
      (∑ i ∈ Finset.Icc 1 (n/2),
        traceF n (c i*(a^(2^i)*b+a*b^(2^i)))) = 0) :
    ∃ e : K, bit e ∧ traceF n (c 1*k)=0 ∧
      ∀ x : K, (∑ i ∈ Finset.Icc 1 (n/2), traceF n (c i*x^(2^i+1))) =
        traceF n (c 1*x^3)+e*traceF n ((k⁻¹)^3*x^9) := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hperiod (x : K) : x^(2^n)=x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have hpair : ∃ a b : K, a*b*(a+b)=k := by
    by_contra hnone
    have htr (x : K) (hx : x≠0) : traceF n (k*x^3)=1 := by
      have he : k/(x⁻¹)^3=k*x^3 := by rw [inv_pow,div_inv_eq_mul]
      rcases traceF_bit h2 n hperiod (k*x^3) with hz | hz
      · have hz' : traceF n (k/(x⁻¹)^3)=0 := by rw [he,hz]
        obtain ⟨b,hb⟩ := (singular_pair_trace_iff n (by omega) hcard k x⁻¹
          (inv_ne_zero hx)).mp hz'
        exact False.elim (hnone ⟨x⁻¹,b,hb⟩)
      · exact hz
    let M : ℕ := 2^n-1
    let E (j : ℕ) : ℕ := if j=n then 0 else if j=n-1 then 2^(n-1)+1 else 3*2^j
    let W (j : ℕ) : K := if j=n then 1 else k^(2^j)
    have hq : 2 ≤ (2:ℕ)^(n-2) := by
      have h := pow2_mono 1 (n-2) (by omega)
      simpa using h
    have hhalf : (2:ℕ)^(n-1)=2*2^(n-2) := by
      conv_lhs => rw [show n-1=n-2+1 by omega,pow_succ]
      omega
    have hfull : (2:ℕ)^n=4*2^(n-2) := by
      conv_lhs => rw [show n=n-2+2 by omega,pow_add]
      norm_num <;> omega
    have hM : 0<M := by dsimp [M]; omega
    have hbound (j : ℕ) (hj : j ∈ Finset.range (n+1)) : E j ≤ M-1 := by
      have hj' := Finset.mem_range.mp hj
      by_cases hjn : j=n
      · simp [E,hjn]
      · by_cases hjlast : j=n-1
        · have hnlast : n-1 ≠ n := by omega
          rw [hjlast]
          simp only [E,if_neg hnlast,if_pos rfl,if_true,M]
          omega
        · have hp := pow2_mono j (n-2) (by omega)
          simp [E,hjn,hjlast,M]
          omega
    have hpositive (j : ℕ) (hj : j<n) : E j≠0 := by
      have hjn : j≠n := by omega
      have hp : 0 < (2:ℕ)^j := pow_pos (by decide) _
      by_cases hlast : j=n-1 <;> simp [E,hjn,hlast] <;> omega
    have hv (x : K) (hx : x≠0) :
        (∑ j ∈ Finset.range (n+1), W j*x^(E j))=0 := by
      have hper : x^M=1 := by
        dsimp [M]
        rw [← hcard]
        exact FiniteField.pow_card_sub_one_eq_one x hx
      have hs : (∑ j ∈ Finset.range n, W j*x^(E j))=traceF n (k*x^3) := by
        unfold traceF
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hjn : j≠n := by omega
        by_cases hlast : j=n-1
        · have hex : 3*2^j=(2^(n-1)+1)+M := by
            rw [hlast]
            dsimp [M]
            omega
          simp only [W,E,if_neg hjn,if_pos hlast,mul_pow,← pow_mul]
          rw [hex, pow_add x (2^(n-1)+1) M, hper, mul_one]
        · simp [W,E,hjn,hlast,mul_pow,← pow_mul]
      rw [Finset.sum_range_succ,hs,htr x hx]
      simp [W,E]
      linear_combination h2
    have hz := coefficient_fibers_zero (Finset.range (n+1)) E W (M-1)
      hbound (by rw [hcard]; exact Nat.sub_lt hM (by decide)) hv 0
    have hf : (Finset.range (n+1)).filter (fun j => E j=0)={n} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
      constructor
      · rintro ⟨hj,he⟩
        by_contra hne
        exact hpositive j (by omega) he
      · rintro rfl
        simp [E]
    rw [hf,Finset.sum_singleton] at hz
    have hbad : (1 : K) = 0 := by simpa [W] using hz
    exact one_ne_zero hbad
  obtain ⟨d,dhigh,dlow,hd2,hd3,hmon,hpol⟩ :=
    low_gap_normalization_from_polar n hn hcard c k hk hpolar
  have htrace0 : traceF n (0:K)=0 := by
    simp [traceF,pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)]
  have hsum (f : ℕ → K) :
      (∑ i ∈ Finset.Icc 1 (n/2), traceF n (d i*f i)) =
        traceF n (c 1*f 1)+traceF n (d 3*f 3) := by
    have hsub : Finset.Icc 1 3 ⊆ Finset.Icc 1 (n/2) := by
      intro i hi
      have h := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨h.1,by omega⟩
    have he : (∑ i ∈ Finset.Icc 1 3, traceF n (d i*f i)) =
        ∑ i ∈ Finset.Icc 1 (n/2), traceF n (d i*f i) := by
      apply Finset.sum_subset hsub
      intro i hi hnot
      have h := Finset.mem_Icc.mp hi
      have hi' : 3 < i := by
        by_contra hle
        exact hnot (Finset.mem_Icc.mpr ⟨h.1,by omega⟩)
      rw [dhigh i hi',zero_mul,htrace0]
    rw [← he,show Finset.Icc (1:ℕ) 3={1,2,3} by decide]
    norm_num [dlow 1 (by decide),hd2,htrace0]
  obtain ⟨a,b,hab⟩ := hpair
  have hp := hpol a b hab
  rw [hsum (fun i => a^(2^i)*b+a*b^(2^i))] at hp
  norm_num at hp
  have hcube : a^2*b+a*b^2=k := by linear_combination hab
  have h9 : traceF n (d 3*(a^8*b+a*b^8))=0 := by
    rcases hd3 with he | he
    · rw [he,zero_mul,htrace0]
    · rw [he]
      exact ninth_singular_trace h2 n hperiod k a b hk hab
  rw [hcube,h9,add_zero] at hp
  rcases hd3 with he | he
  · refine ⟨0,Or.inl rfl,hp,?_⟩
    intro x
    rw [hmon x,hsum (fun i => x^(2^i+1))]
    norm_num [he,htrace0]
  · refine ⟨1,Or.inr rfl,hp,?_⟩
    intro x
    rw [hmon x,hsum (fun i => x^(2^i+1))]
    norm_num [he]

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.low_gap_classification_from_polar


/- Milestone 3: assemble the actual classified predicate from a
   quadratic trace representation and the original singular kernel.
   Existence of that representation is the remaining quadratic step. -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 3000000 in
theorem kernel_classified_of_trace_representation {K : Type*} [Field K]
    [Fintype K] [CharP K 2]
    (n : ℕ) (hn : 7 ≤ n) (hcard : Fintype.card K = 2^n)
    (k : K) (hk : k ≠ 0) (h : K → K)
    (hbit : ∀ x, bit (h x)) (hker : singularKernel k h)
    (d : K) (l : K →+ K) (c : ℕ → K)
    (hrep : ∀ x : K, h x = d+l x+
      ∑ i ∈ Finset.Icc 1 (n/2), traceF n (c i*x^(2^i+1))) :
    classified n k h := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hperiod (x : K) : x^(2^n)=x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have htrace0 : traceF n (0:K)=0 := by simp [traceF]
  have hzero : (∑ i ∈ Finset.Icc 1 (n/2), traceF n (c i*(0:K)^(2^i+1)))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [zero_pow (Nat.succ_ne_zero (2^i)),mul_zero,htrace0]
  have hd : h 0=d := by rw [hrep, map_zero,hzero,add_zero,add_zero]
  have hpolar : ∀ a b : K, a*b*(a+b)=k →
      (∑ i ∈ Finset.Icc 1 (n/2),
        traceF n (c i*(a^(2^i)*b+a*b^(2^i))))=0 := by
    intro a b hab
    have hp := hker 0 a b hab
    simp only [zero_add] at hp
    rw [hd] at hp
    simp only [hrep,map_add] at hp
    have hsum :
        (∑ i ∈ Finset.Icc 1 (n/2), traceF n (c i*(a+b)^(2^i+1)))+
        (∑ i ∈ Finset.Icc 1 (n/2), traceF n (c i*a^(2^i+1)))+
        (∑ i ∈ Finset.Icc 1 (n/2), traceF n (c i*b^(2^i+1))) =
        ∑ i ∈ Finset.Icc 1 (n/2),
          traceF n (c i*(a^(2^i)*b+a*b^(2^i))) := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← traceF_add h2,← traceF_add h2]
      congr 1
      simp only [pow_succ,pow_two_pow_add h2]
      linear_combination (c i*(a^(2^i)*a+b^(2^i)*b))*h2
    linear_combination hp-hsum-(2*d+l a+l b)*h2
  obtain ⟨e,he,hck,hform⟩ := low_gap_classification_from_polar n hn hcard c k hk hpolar
  have hfinal (x : K) :
      h x=d+l x+traceF n (c 1*x^3)+e*traceF n ((k⁻¹)^3*x^9) := by
    rw [hrep,hform]
    ring
  have hdbit : bit d := by rw [← hd]; exact hbit 0
  have hbitAdd (a b : K) (ha : bit a) (hb : bit b) : bit (a+b) := by
    rcases ha with h | h <;> rcases hb with h' | h' <;> rw [h,h']
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl (by linear_combination h2)
  have hbitMul (a b : K) (ha : bit a) (hb : bit b) : bit (a*b) := by
    rcases ha with h | h <;> rcases hb with h' | h' <;> rw [h,h']
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  have hlbit (x : K) : bit (l x) := by
    have h1 := traceF_bit h2 n hperiod (c 1*x^3)
    have h9 := traceF_bit h2 n hperiod ((k⁻¹)^3*x^9)
    have hb := hbitAdd _ _ (hbitAdd _ _ (hbitAdd _ _ (hbit x) hdbit) h1)
      (hbitMul _ _ he h9)
    have hEq : h x+d+traceF n (c 1*x^3)+e*traceF n ((k⁻¹)^3*x^9)=l x := by
      linear_combination hfinal x+(d+traceF n (c 1*x^3)+e*traceF n ((k⁻¹)^3*x^9))*h2
    rw [hEq] at hb
    exact hb
  exact ⟨d,c 1,e,l,hdbit,he,hlbit,hck,hfinal⟩

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.kernel_classified_of_trace_representation


/- Milestone 3: interpolation of an additive endomorphism using
   exactly n Frobenius powers. The finite interpolation map is an
   injective self-map of K^n, hence surjective. -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 3000000 in
theorem quadratic_linearized_representation {K : Type*} [Field K]
    [Fintype K] [CharP K 2] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (f : K →+ K) :
    ∃ a : Fin n → K, ∀ x : K, f x=∑ i : Fin n, a i*x^(2^i.val) := by
  classical
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hrank : Module.finrank (ZMod 2) K=n := by
    have hc := Fintype.card_congr (Module.finBasis (ZMod 2) K).equivFun.toEquiv
    have he : (2:ℕ)^Module.finrank (ZMod 2) K=2^n := by
      simpa [hcard,ZMod.card] using hc.symm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hh | hh
    · have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hh
      omega
    · have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hh
      omega
  let b := Module.finBasisOfFinrankEq (ZMod 2) K hrank
  let A (a : Fin n → K) : K →+ K :=
    { toFun := fun x => ∑ i : Fin n, a i*x^(2^i.val)
      map_zero' := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0)),mul_zero]
      map_add' := by
        intro x y
        simp only [pow_two_pow_add h2,mul_add,Finset.sum_add_distrib] }
  let E (a : Fin n → K) : Fin n → K := fun i => A a (b i)
  have hbound (i : Fin n) : (2:ℕ)^i.val ≤ 2^(n-1) :=
    pow2_mono i.val (n-1) (by have := i.isLt; omega)
  have hdeg : (2:ℕ)^(n-1) < Fintype.card K-1 := by
    rw [hcard]
    have hp : 2 ≤ (2:ℕ)^(n-1) := by
      have h := pow2_mono 1 (n-1) (by omega)
      simpa using h
    have he : (2:ℕ)^n=2^(n-1)*2 := by
      conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
    omega
  have hinj : Function.Injective E := by
    intro u v huv
    have hlin : (A u).toZModLinearMap 2 = (A v).toZModLinearMap 2 := by
      apply b.ext
      intro i
      exact congrFun huv i
    have hvan (x : K) (_ : x≠0) :
        (∑ i : Fin n, (u i-v i)*x^(2^i.val))=0 := by
      have he := congrArg (fun L : K →ₗ[ZMod 2] K => L x) hlin
      change (∑ i : Fin n, u i*x^(2^i.val))=∑ i : Fin n, v i*x^(2^i.val) at he
      simp only [sub_mul,Finset.sum_sub_distrib,he,sub_self]
    have hz := coefficient_fibers_zero (Finset.univ : Finset (Fin n))
      (fun i => (2:ℕ)^i.val) (fun i => u i-v i) (2^(n-1))
      (fun i _ => hbound i) hdeg hvan
    funext i
    have hf : (Finset.univ : Finset (Fin n)).filter
        (fun j => (2:ℕ)^j.val=2^i.val)={i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro he
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hh | hh
        · have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hh
          omega
        · have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hh
          omega
      · rintro rfl
        rfl
    have h := hz (2^i.val)
    rw [hf,Finset.sum_singleton] at h
    exact sub_eq_zero.mp h
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hinj (fun i => f (b i))
  have hlin : (A a).toZModLinearMap 2=f.toZModLinearMap 2 := by
    apply b.ext
    intro i
    exact congrFun ha i
  refine ⟨a,fun x => ?_⟩
  have he := congrArg (fun L : K →ₗ[ZMod 2] K => L x) hlin
  exact he.symm

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.quadratic_linearized_representation


/- Milestone 3: represent the Boolean bilinear polar form by a trace
   paired with a linearized polynomial, without assuming the existence
   of a trace-dual basis. -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 4000000 in
theorem quadratic_bilinear_trace_representation {K : Type*} [Field K]
    [Fintype K] [CharP K 2] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (B : K → K → K)
    (hbit : ∀ x y, bit (B x y))
    (haddL : ∀ x z y, B (x+z) y=B x y+B z y)
    (haddR : ∀ x y z, B x (y+z)=B x y+B x z) :
    ∃ a : Fin n → K, ∀ x y : K,
      B x y=traceF n (y*(∑ i : Fin n, a i*x^(2^i.val))) := by
  classical
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hperiod (x : K) : x^(2^n)=x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have htrace0 : traceF n (0:K)=0 := by simp [traceF]
  obtain ⟨w,hw⟩ := traceF_has_one h2 n (by omega) hcard hperiod
  have hrank : Module.finrank (ZMod 2) K=n := by
    have hc := Fintype.card_congr (Module.finBasis (ZMod 2) K).equivFun.toEquiv
    have he : (2:ℕ)^Module.finrank (ZMod 2) K=2^n := by
      simpa [hcard,ZMod.card] using hc.symm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hh | hh
    · have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hh
      omega
    · have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hh
      omega
  let b := Module.finBasisOfFinrankEq (ZMod 2) K hrank
  let T (u : K) : K →+ K :=
    { toFun := fun y => traceF n (y*u)
      map_zero' := by rw [zero_mul,htrace0]
      map_add' := by intro y z; rw [add_mul,traceF_add h2] }
  have hnondeg (u v : K) (he : ∀ y, T u y=T v y) : u=v := by
    by_contra hne
    have hd : u-v≠0 := sub_ne_zero.mpr hne
    let y := w/(u-v)
    have hy : y*(u-v)=w := div_mul_cancel₀ w hd
    have ht : traceF n (y*(u-v))=0 := by
      have he' : traceF n (y*u)=traceF n (y*v) := he y
      have hneg : -v=v := by linear_combination -v*h2
      rw [sub_eq_add_neg,hneg,mul_add,traceF_add h2,he']
      linear_combination traceF n (y*v)*h2
    rw [hy,hw] at ht
    exact one_ne_zero ht
  let encode (z : K) : ZMod 2 := if z=0 then 0 else 1
  have henc (u v : K) (hu : bit u) (hv : bit v)
      (he : encode u=encode v) : u=v := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [encode] at he ⊢
  let E (u : K) : K := b.equivFun.symm (fun i => encode (T u (b i)))
  have hinj : Function.Injective E := by
    intro u v he
    have hcoords : (fun i => encode (T u (b i)))=
        (fun i => encode (T v (b i))) := by
      exact b.equivFun.symm.injective he
    have hlin : (T u).toZModLinearMap 2=(T v).toZModLinearMap 2 := by
      apply b.ext
      intro i
      exact henc _ _ (traceF_bit h2 n hperiod _) (traceF_bit h2 n hperiod _)
        (congrFun hcoords i)
    apply hnondeg u v
    intro y
    exact congrArg (fun L : K →ₗ[ZMod 2] K => L y) hlin
  have hex (x : K) : ∃ u : K, ∀ y : K, T u y=B x y := by
    let G : K →+ K :=
      { toFun := B x
        map_zero' := by
          have he := haddR x 0 0
          simp only [zero_add] at he
          linear_combination -he
        map_add' := haddR x }
    obtain ⟨u,hu⟩ := Finite.surjective_of_injective hinj
      (b.equivFun.symm (fun i => encode (B x (b i))))
    have hcoords : (fun i => encode (T u (b i)))=
        (fun i => encode (B x (b i))) := by
      exact b.equivFun.symm.injective hu
    have hlin : (T u).toZModLinearMap 2=G.toZModLinearMap 2 := by
      apply b.ext
      intro i
      exact henc _ _ (traceF_bit h2 n hperiod _) (hbit x (b i))
        (congrFun hcoords i)
    exact ⟨u,fun y => congrArg (fun L : K →ₗ[ZMod 2] K => L y) hlin⟩
  choose f hf using hex
  let L : K →+ K :=
    { toFun := f
      map_zero' := by
        apply hnondeg (f 0) 0
        intro y
        have he := haddL 0 0 y
        simp only [zero_add] at he
        have hz : B 0 y=0 := by linear_combination -he
        rw [hf 0 y,hz]
        change 0=traceF n (y*0)
        rw [mul_zero,htrace0]
      map_add' := by
        intro x z
        apply hnondeg (f (x+z)) (f x+f z)
        intro y
        rw [hf (x+z) y,haddL]
        change B x y+B z y=traceF n (y*(f x+f z))
        rw [mul_add,traceF_add h2]
        exact congrArg₂ (· + ·) (hf x y).symm (hf z y).symm }
  obtain ⟨a,ha⟩ := quadratic_linearized_representation n hn hcard L
  refine ⟨a,fun x y => ?_⟩
  have he := ha x
  change f x=∑ i : Fin n, a i*x^(2^i.val) at he
  have h := hf x y
  change traceF n (y*f x)=B x y at h
  rw [he] at h
  exact h.symm

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.quadratic_bilinear_trace_representation


/- Milestone 3: symmetry forces Frobenius-conjugate coefficients.
   The adjoint is obtained by rotating the Frobenius exponent in the
   trace, then using the already audited coefficient extraction. -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 4000000 in
theorem quadratic_symmetric_coefficients {K : Type*} [Field K]
    [Fintype K] [CharP K 2] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (a : Fin n → K)
    (hsym : ∀ x y : K,
      traceF n (y*(∑ i : Fin n, a i*x^(2^i.val))) =
      traceF n (x*(∑ i : Fin n, a i*y^(2^i.val)))) :
    ∀ i j : Fin n, i.val+j.val=n → a i=(a j)^(2^i.val) := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hperiod (x : K) : x^(2^n)=x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have htrace0 : traceF n (0:K)=0 := by simp [traceF]
  have hshift (m : ℕ) (z : K) : traceF n (z^(2^m))=traceF n z := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul, traceF_square n hperiod,ih]
  have htrsum (S : Finset (Fin n)) (f : Fin n → K) :
      traceF n (∑ i ∈ S,f i)=∑ i ∈ S,traceF n (f i) := by
    induction S using Finset.induction_on with
    | empty => simp [htrace0]
    | @insert i S hi ih => simp only [Finset.sum_insert hi,traceF_add h2,ih]
  let r (i : Fin n) : Fin n :=
    ⟨if i.val=0 then 0 else n-i.val, by
      have hi := i.isLt
      split <;> omega⟩
  have hrv (i : Fin n) : (r i).val=(if i.val=0 then 0 else n-i.val) := rfl
  have hr (i : Fin n) : r (r i)=i := by
    apply Fin.ext
    rw [hrv,hrv]
    have hi := i.isLt
    by_cases hz : i.val=0
    · simp [hz]
    · simp [hz,show n-i.val≠0 by omega]
      omega
  let p : Equiv.Perm (Fin n) :=
    { toFun := r, invFun := r, left_inv := hr, right_inv := hr }
  have hterm (x y : K) (i : Fin n) :
      traceF n (x*(a i*y^(2^i.val))) =
        traceF n (y*((a i)^(2^(r i).val)*x^(2^(r i).val))) := by
    by_cases hz : i.val=0
    · have hr0 : (r i).val=0 := by simp [hrv,hz]
      simp only [hz,hr0,pow_zero,pow_one]
      congr 1
      ring
    · have hi := i.isLt
      have he : i.val+(r i).val=n := by
        simp [hrv,hz] <;> omega
      have hy : (y^(2^i.val))^(2^(r i).val)=y := by
        rw [← pow_mul,← pow_add,he,hperiod]
      calc
        _ = traceF n ((x*(a i*y^(2^i.val)))^(2^(r i).val)) :=
          (hshift _ _).symm
        _ = _ := by
          rw [mul_pow,mul_pow,hy]
          congr 1
          ring
  have hadj (x y : K) :
      traceF n (x*(∑ i : Fin n,a i*y^(2^i.val))) =
        traceF n (y*(∑ i : Fin n,(a (r i))^(2^i.val)*x^(2^i.val))) := by
    simp only [Finset.mul_sum,htrsum]
    apply Fintype.sum_equiv p
    intro i
    change traceF n (x*(a i*y^(2^i.val))) =
      traceF n (y*((a (r (r i)))^(2^(r i).val)*x^(2^(r i).val)))
    rw [hr]
    exact hterm x y i
  obtain ⟨w,hw⟩ := traceF_has_one h2 n (by omega) hcard hperiod
  have hvan (x : K) (_ : x≠0) :
      (∑ i : Fin n, (a i-(a (r i))^(2^i.val))*x^(2^i.val))=0 := by
    let u := ∑ i : Fin n,a i*x^(2^i.val)
    let v := ∑ i : Fin n,(a (r i))^(2^i.val)*x^(2^i.val)
    have huv : u=v := by
      by_contra hne
      have hd : u-v≠0 := sub_ne_zero.mpr hne
      let y := w/(u-v)
      have hy : y*(u-v)=w := div_mul_cancel₀ w hd
      have he : traceF n (y*u)=traceF n (y*v) :=
        (hsym x y).trans (hadj x y)
      have hneg : -v=v := by linear_combination -v*h2
      have ht : traceF n (y*(u-v))=0 := by
        rw [sub_eq_add_neg,hneg,mul_add,traceF_add h2,he]
        linear_combination traceF n (y*v)*h2
      rw [hy,hw] at ht
      exact one_ne_zero ht
    simp only [sub_mul,Finset.sum_sub_distrib]
    change u-v=0
    exact sub_eq_zero.mpr huv
  have hdeg : (2:ℕ)^(n-1) < Fintype.card K-1 := by
    rw [hcard]
    have hp : 2 ≤ (2:ℕ)^(n-1) := by
      have h := pow2_mono 1 (n-1) (by omega)
      simpa using h
    have he : (2:ℕ)^n=2^(n-1)*2 := by
      conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
    omega
  have hcoeff (i : Fin n) : a i=(a (r i))^(2^i.val) := by
    have hz := coefficient_fibers_zero (Finset.univ : Finset (Fin n))
      (fun j => (2:ℕ)^j.val) (fun j => a j-(a (r j))^(2^j.val))
      (2^(n-1)) (fun j _ => pow2_mono j.val (n-1) (by have := j.isLt; omega))
      hdeg hvan (2^i.val)
    have hf : (Finset.univ : Finset (Fin n)).filter
        (fun j => (2:ℕ)^j.val=2^i.val)={i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro he
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hh | hh
        · have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hh
          omega
        · have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hh
          omega
      · rintro rfl
        rfl
    rw [hf,Finset.sum_singleton] at hz
    exact sub_eq_zero.mp hz
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hi0 : i.val≠0 := by omega
  have he : r i=j := by
    apply Fin.ext
    rw [hrv,if_neg hi0]
    omega
  simpa only [he] using hcoeff i

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.quadratic_symmetric_coefficients


/- Milestone 3: construct the even midpoint coefficient directly.
   No new subfield or relative trace infrastructure is needed. -/
namespace HackingMath.CoefficientBridge

theorem quadratic_midpoint_coefficient {K : Type*} [Field K]
    [Fintype K] [CharP K 2] (m : ℕ) (hm : 0 < m)
    (hcard : Fintype.card K=2^(2*m)) (A : K)
    (hA : A^(2^m)=A) :
    ∃ c : K, c+c^(2^m)=A := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hperiod (x : K) : x^(2^(2*m))=x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have hhalf (x : K) : (x^(2^m))^(2^m)=x := by
    rw [← pow_mul,← pow_add,show m+m=2*m by omega]
    exact hperiod x
  obtain ⟨w,hw⟩ := traceF_has_one h2 (2*m) (by omega) hcard hperiod
  let z := w+w^(2^m)
  have hzfix : z^(2^m)=z := by
    dsimp [z]
    rw [pow_two_pow_add h2,hhalf]
    ring
  have hz : z≠0 := by
    intro he
    have hwfix : w^(2^m)=w := by
      dsimp [z] at he
      linear_combination he-w*h2
    have hs : (∑ j ∈ Finset.range m,w^(2^(m+j))) =
        ∑ j ∈ Finset.range m,w^(2^j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_add,pow_mul,hwfix]
    have hzero : traceF (2*m) w=0 := by
      simp only [traceF,show 2*m=m+m by omega,Finset.sum_range_add,hs]
      linear_combination (∑ j ∈ Finset.range m,w^(2^j))*h2
    rw [hw] at hzero
    exact one_ne_zero hzero
  refine ⟨A*w/z,?_⟩
  rw [div_pow,mul_pow,hA,hzfix]
  calc
    A*w/z+A*w^(2^m)/z = A*(w+w^(2^m))/z := by ring
    _ = A := by
      change A*z/z=A
      exact mul_div_cancel_right₀ A hz

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.quadratic_midpoint_coefficient


/- Milestone 3: fold the conjugate coefficients, then eliminate the
   remaining diagonal coefficient by alternation. -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 6000000 in
theorem quadratic_polar_reconstruction {K : Type*} [Field K]
    [Fintype K] [CharP K 2] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (B : K → K → K)
    (hbit : ∀ x y, bit (B x y))
    (haddL : ∀ x z y, B (x+z) y=B x y+B z y)
    (haddR : ∀ x y z, B x (y+z)=B x y+B x z)
    (hsym : ∀ x y, B x y=B y x)
    (halt : ∀ x, B x x=0) :
    ∃ c : ℕ → K, ∀ x y : K,
      B x y=∑ i ∈ Finset.Icc 1 (n/2),
        traceF n (c i*(x^(2^i)*y+x*y^(2^i))) := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hperiod (x : K) : x^(2^n)=x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have htrace0 : traceF n (0:K)=0 := by simp [traceF]
  obtain ⟨a,ha⟩ := quadratic_bilinear_trace_representation n hn hcard B hbit haddL haddR
  have hs := quadratic_symmetric_coefficients n hn hcard a
    (fun x y => (ha x y).symm.trans ((hsym x y).trans (ha y x)))
  let o : Fin n := ⟨0,by omega⟩
  let m : Fin n := ⟨n/2,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v : K, n=2*(n/2) → v+v^(2^(n/2))=a m := by
    by_cases he : n=2*(n/2)
    · have hm : (m:ℕ)+(m:ℕ)=n := by change n/2+n/2=n; omega
      have hfix : (a m)^(2^(n/2))=a m := (hs m m hm).symm
      obtain ⟨v,hv⟩ := quadratic_midpoint_coefficient (n/2) (by omega)
        (by rw [← he]; exact hcard) (a m) hfix
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun h => False.elim (he h)⟩
  let C (i : Fin n) : K :=
    if i.val=0 then 0 else if 2*i.val<n then a i else if 2*i.val=n then v else 0
  let r (i : Fin n) : Fin n :=
    ⟨if i.val=0 then 0 else n-i.val, by
      have hi := i.isLt
      split <;> omega⟩
  have hrv (i : Fin n) : (r i).val=(if i.val=0 then 0 else n-i.val) := rfl
  have hr (i : Fin n) : r (r i)=i := by
    apply Fin.ext
    rw [hrv,hrv]
    have hi := i.isLt
    by_cases hz : i.val=0
    · simp [hz]
    · simp [hz,show n-i.val≠0 by omega] <;> omega
  let p : Equiv.Perm (Fin n) :=
    { toFun := r, invFun := r, left_inv := hr, right_inv := hr }
  let D (i : Fin n) : K := if i=o then a i else 0
  have hcoef (i : Fin n) : a i=C i+(C (r i))^(2^i.val)+D i := by
    have hi := i.isLt
    by_cases hz : i.val=0
    · have ho : i=o := Fin.ext hz
      have hr0 : (r i).val=0 := by simp [hrv,hz]
      have hc : C i=0 := by simp [C,hz]
      have hc' : C (r i)=0 := by simp [C,hr0]
      rw [hc,hc']
      simp [D,ho,pow_ne_zero _ (by decide : (2:ℕ)≠0)]
    · have hio : i≠o := by
        intro he
        exact hz (congrArg Fin.val he)
      have hri : (r i).val=n-i.val := by simp [hrv,hz]
      have hr0 : (r i).val≠0 := by omega
      have hcomp : i.val+(r i).val=n := by omega
      by_cases hlo : 2*i.val<n
      · have hhi : ¬ 2*(r i).val<n := by omega
        have hmid : 2*(r i).val≠n := by omega
        simp [C,D,hz,hio,hlo,hr0,hhi,hmid]
      · by_cases hmid : 2*i.val=n
        · have he : n=2*(n/2) := by omega
          have him : i=m := by apply Fin.ext; change i.val=n/2; omega
          have hri' : r i=i := by apply Fin.ext; omega
          have hv' : v+v^(2^i.val)=a i := by
            rw [him]
            exact hv he
          simp only [C,D,if_neg hz,if_neg hlo,if_pos hmid,if_neg hio,hri',add_zero]
          exact hv'.symm
        · have hrlow : 2*(r i).val<n := by omega
          simpa [C,D,hz,hlo,hmid,hio,hr0,hrlow] using hs i (r i) hcomp
  have hshift (j : ℕ) (z : K) : traceF n (z^(2^j))=traceF n z := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,pow_mul,traceF_square n hperiod,ih]
  have htrsum (S : Finset (Fin n)) (f : Fin n → K) :
      traceF n (∑ i ∈ S,f i)=∑ i ∈ S,traceF n (f i) := by
    induction S using Finset.induction_on with
    | empty => simp [htrace0]
    | @insert i S hi ih => simp only [Finset.sum_insert hi,traceF_add h2,ih]
  have hterm (x y : K) (i : Fin n) :
      traceF n (C i*(x*y^(2^i.val))) =
        traceF n (y*((C i)^(2^(r i).val)*x^(2^(r i).val))) := by
    by_cases hz : i.val=0
    · simp [C,hz,htrace0]
    · have hi := i.isLt
      have he : i.val+(r i).val=n := by simp [hrv,hz] <;> omega
      have hy : (y^(2^i.val))^(2^(r i).val)=y := by
        rw [← pow_mul,← pow_add,he,hperiod]
      calc
        _ = traceF n ((C i*(x*y^(2^i.val)))^(2^(r i).val)) := (hshift _ _).symm
        _ = _ := by rw [mul_pow,mul_pow,hy]; congr 1; ring
  have hadj (x y : K) :
      (∑ i : Fin n,traceF n (C i*(x*y^(2^i.val)))) =
        ∑ i : Fin n,traceF n (y*((C (r i))^(2^i.val)*x^(2^i.val))) := by
    apply Fintype.sum_equiv p
    intro i
    change traceF n (C i*(x*y^(2^i.val))) =
      traceF n (y*((C (r (r i)))^(2^(r i).val)*x^(2^(r i).val)))
    rw [hr]
    exact hterm x y i
  have hd (x y : K) :
      (∑ i : Fin n,traceF n (y*(D i*x^(2^i.val)))) =
        traceF n (y*(a o*x)) := by
    rw [Finset.sum_eq_single o]
    · simp [D,o]
    · intro i hi hne
      simp [D,hne,htrace0]
    · simp
  have hfold (x y : K) :
      B x y=(∑ i : Fin n,traceF n (C i*(x^(2^i.val)*y+x*y^(2^i.val))))+
        traceF n (y*(a o*x)) := by
    rw [ha,Finset.mul_sum,htrsum]
    calc
      _ = ∑ i : Fin n,
          (traceF n (C i*(x^(2^i.val)*y))+
           traceF n (y*((C (r i))^(2^i.val)*x^(2^i.val)))+
           traceF n (y*(D i*x^(2^i.val)))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcoef i]
        simp only [add_mul,mul_add,traceF_add h2]
        congr 1 <;> congr 1 <;> ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← hadj,hd,← Finset.sum_add_distrib]
        apply congrArg (fun z : K => z+traceF n (y*(a o*x)))
        apply Finset.sum_congr rfl
        intro i hi
        rw [mul_add,traceF_add h2]
  have hdiag (x : K) : traceF n (x*(a o*x))=0 := by
    have he := hfold x x
    rw [halt] at he
    have hz : (∑ i : Fin n,traceF n (C i*(x^(2^i.val)*x+x*x^(2^i.val))))=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hh : x^(2^i.val)*x+x*x^(2^i.val)=0 := by
        linear_combination (x^(2^i.val)*x)*h2
      rw [hh,mul_zero,htrace0]
    rw [hz,zero_add] at he
    exact he.symm
  have ha0 : a o=0 := by
    by_contra hne
    obtain ⟨w,hw⟩ := traceF_has_one h2 n (by omega) hcard hperiod
    let z := w/a o
    let x := z^(2^(n-1))
    have hx : x^2=z := by
      dsimp [x]
      rw [← pow_mul,← pow_succ,show n-1+1=n by omega,hperiod]
    have he : x*(a o*x)=w := by
      calc
        _ = x^2*a o := by ring
        _ = w := by rw [hx]; exact div_mul_cancel₀ w hne
    have hz := hdiag x
    rw [he,hw] at hz
    exact one_ne_zero hz
  let c (i : ℕ) : K := if hi : i<n then C ⟨i,hi⟩ else 0
  refine ⟨c,fun x y => ?_⟩
  rw [hfold,ha0,zero_mul,mul_zero,htrace0,add_zero]
  let S : Finset (Fin n) := Finset.univ.filter (fun i => 1 ≤ i.val ∧ i.val ≤ n/2)
  have hS :
      (∑ i : Fin n,traceF n (C i*(x^(2^i.val)*y+x*y^(2^i.val)))) =
        ∑ i ∈ S,traceF n (C i*(x^(2^i.val)*y+x*y^(2^i.val))) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    have hb : ¬ (1 ≤ i.val ∧ i.val ≤ n/2) := by
      intro h
      exact hnot (Finset.mem_filter.mpr ⟨hi,h⟩)
    have hc : C i=0 := by
      by_cases hz : i.val=0
      · simp [C,hz]
      · have hhi : ¬ 2*i.val<n := by omega
        have hm : 2*i.val≠n := by omega
        simp [C,hz,hhi,hm]
    rw [hc,zero_mul,htrace0]
  rw [hS]
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2
  · intro i hi j hj he
    exact Fin.ext he
  · intro i hi
    have hh := Finset.mem_Icc.mp hi
    let j : Fin n := ⟨i,by omega⟩
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,rfl⟩
  · intro i hi
    simp [c,i.isLt]

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.quadratic_polar_reconstruction


/- Milestone 3 endpoint: classify every bit-valued singular-kernel
   function with biadditive polar form (the quadratic case). -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 4000000 in
theorem hypothesis_Q {K : Type*} [Field K]
    [Fintype K] [CharP K 2] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (h : K → K) (hbit : ∀ x, bit (h x))
    (hker : singularKernel k h)
    (hquad : ∀ x z y : K,
      h (x+z+y)+h (x+z)+h y+h 0 =
        (h (x+y)+h x+h y+h 0)+(h (z+y)+h z+h y+h 0)) :
    classified n k h := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  let B (x y : K) := h (x+y)+h x+h y+h 0
  have hsym (x y : K) : B x y=B y x := by
    dsimp [B]
    rw [add_comm x y]
    ring
  have halt (x : K) : B x x=0 := by
    have hx : x+x=0 := by linear_combination x*h2
    dsimp [B]
    rw [hx]
    linear_combination (h 0+h x)*h2
  have haddL (x z y : K) : B (x+z) y=B x y+B z y := hquad x z y
  have haddR (x y z : K) : B x (y+z)=B x y+B x z := by
    rw [hsym x (y+z),haddL,hsym y x,hsym z x]
  have hbitAdd (a b : K) (ha : bit a) (hb : bit b) : bit (a+b) := by
    rcases ha with he | he <;> rcases hb with hf | hf <;> rw [he,hf]
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl (by linear_combination h2)
  have hBbit (x y : K) : bit (B x y) :=
    hbitAdd _ _ (hbitAdd _ _ (hbitAdd _ _ (hbit (x+y)) (hbit x)) (hbit y)) (hbit 0)
  obtain ⟨c,hc⟩ := quadratic_polar_reconstruction n hn hcard B hBbit haddL haddR hsym halt
  let Q (x : K) := ∑ i ∈ Finset.Icc 1 (n/2), traceF n (c i*x^(2^i+1))
  have htrace0 : traceF n (0:K)=0 := by simp [traceF]
  have hQ0 : Q 0=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [zero_pow (Nat.succ_ne_zero (2^i)),mul_zero,htrace0]
  have hp (x y : K) : Q (x+y)+Q x+Q y=B x y := by
    rw [hc]
    dsimp [Q]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← traceF_add h2,← traceF_add h2]
    congr 1
    simp only [pow_succ,pow_two_pow_add h2]
    linear_combination (c i*(x^(2^i)*x+y^(2^i)*y))*h2
  let l : K →+ K :=
    { toFun := fun x => h x-h 0-Q x
      map_zero' := by rw [hQ0]; ring
      map_add' := by
        intro x y
        have he := hp x y
        dsimp [B] at he
        linear_combination -he+(Q x+Q y-h x-h y)*h2 }
  have hrep (x : K) : h x=h 0+l x+Q x := by
    change h x=h 0+(h x-h 0-Q x)+Q x
    ring
  exact kernel_classified_of_trace_representation n hn hcard k hk h hbit hker (h 0) l c hrep

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.hypothesis_Q


/- Milestone 4: reduce arbitrary degree to one local cubic exclusion,
   without a separate formalization of algebraic normal forms. -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 4000000 in
theorem paper001_of_cubic_exclusion {K : Type*} [Field K]
    [Fintype K] [CharP K 2]
    (hcubic : ∀ (n : ℕ), 7 ≤ n → Fintype.card K=2^n →
      ∀ (k : K), k≠0 → ∀ h : K → K,
        (∀ x, bit (h x)) → singularKernel k h →
        (∀ a : K, classified n k (fun x => h (x+a)+h x)) →
        classified n k h) :
    paper001Target K := by
  classical
  intro n hn hcard k hk h hbit
  constructor
  · intro hker
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    let P (f : K → K) : Finset K :=
      Finset.univ.filter (fun a => ∀ x, f (x+a)=f x)
    let M (f : K → K) : ℕ := Fintype.card K-(P f).card
    have hbound (f : K → K) : (P f).card ≤ Fintype.card K := by
      simpa using Finset.card_le_card (Finset.filter_subset (fun a => ∀ x, f (x+a)=f x) Finset.univ)
    have hbitAdd (a b : K) (ha : bit a) (hb : bit b) : bit (a+b) := by
      rcases ha with he | he <;> rcases hb with hf | hf <;> rw [he,hf]
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)
      · exact Or.inl (by linear_combination h2)
    have hzero : classified n k (fun _ : K => 0) := by
      refine ⟨0,0,0,0,Or.inl rfl,Or.inl rfl,?_,?_,?_⟩
      · intro x
        exact Or.inl rfl
      · simp [traceF]
      · intro x
        simp [traceF]
    have hind (r : ℕ) : ∀ f : K → K, M f=r →
        (∀ x, bit (f x)) → singularKernel k f → classified n k f := by
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro f hM hf hfk
        apply hcubic n hn hcard k hk f hf hfk
        intro a
        let D : K → K := fun x => f (x+a)+f x
        change classified n k D
        by_cases hap : a ∈ P f
        · have ha := (Finset.mem_filter.mp hap).2
          have he : D=(fun _ : K => 0) := by
            funext x
            dsimp [D]
            rw [ha x]
            linear_combination f x*h2
          rw [he]
          exact hzero
        · have hsub : P f ⊆ P D := by
            intro b hb
            have hb' := (Finset.mem_filter.mp hb).2
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _,fun x => ?_⟩
            dsimp [D]
            rw [show x+b+a=x+a+b by ring,hb' (x+a),hb' x]
          have haD : a ∈ P D := by
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _,fun x => ?_⟩
            dsimp [D]
            have hh : x+a+a=x := by linear_combination a*h2
            rw [hh,add_comm]
          have hlt : (P f).card < (P D).card := by
            apply Finset.card_lt_card
            exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => hap (he.symm ▸ haD)⟩
          have hb := hbound D
          have hdec : M D<r := by
            dsimp [M] at hM ⊢
            omega
          apply ih (M D) hdec D rfl
          · intro x
            exact hbitAdd _ _ (hf (x+a)) (hf x)
          · intro x b c hbc
            dsimp [D]
            have h1 := hfk (x+a) b c hbc
            have h0 := hfk x b c hbc
            rw [show x+b+c+a=x+a+b+c by ring,
              show x+b+a=x+a+b by ring,show x+c+a=x+a+c by ring]
            linear_combination h1+h0
    exact hind (M h) h rfl hbit hker
  · exact classified_implies_kernel n hcard k hk h

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.paper001_of_cubic_exclusion


/- Milestone 4: derive the exact cubic rigidity problem from actual
   classified first differences, not from an assumed coordinate tensor. -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 4000000 in
theorem cubic_exclusion_of_trace_rigidity {K : Type*} [Field K]
    [Fintype K] [CharP K 2] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hrigid : ∀ S : K → K → K → K,
      (∀ a b c, S a b c=S b a c) →
      (∀ a b c, S a b c=S a c b) →
      (∀ a b, S a a b=0) →
      (∀ a b c d, S (a+b) c d=S a c d+S b c d) →
      (∀ a : K, ∃ u e : K, ∀ b c : K,
        S a b c=traceF n (u*(b^2*c+b*c^2))+
          e*traceF n ((k⁻¹)^3*(b^8*c+b*c^8))) →
      ∀ a b c, S a b c=0)
    (h : K → K) (hbit : ∀ x, bit (h x))
    (hker : singularKernel k h)
    (hdiff : ∀ a : K, classified n k (fun x => h (x+a)+h x)) :
    classified n k h := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  let S (a b c : K) := h (a+b+c)+h (a+b)+h (a+c)+h (b+c)+h a+h b+h c+h 0
  have hswap12 (a b c : K) : S a b c=S b a c := by
    dsimp [S]
    rw [show b+a+c=a+b+c by ring,show b+a=a+b by ring]
    ring
  have hswap23 (a b c : K) : S a b c=S a c b := by
    dsimp [S]
    rw [show a+c+b=a+b+c by ring,show c+b=b+c by ring]
    ring
  have hdiag (a b : K) : S a a b=0 := by
    have haa : a+a=0 := by linear_combination a*h2
    dsimp [S]
    rw [haa,zero_add]
    linear_combination (h b+h 0+h (a+b)+h a)*h2
  have hform (a : K) : ∃ u e : K, ∀ b c : K,
      S a b c=traceF n (u*(b^2*c+b*c^2))+
        e*traceF n ((k⁻¹)^3*(b^8*c+b*c^8)) := by
    obtain ⟨d,u,e,l,_,_,_,_,hf⟩ := hdiff a
    refine ⟨u,e,fun b c => ?_⟩
    let f (x : K) := h (x+a)+h x
    have hS : S a b c=f (b+c)+f b+f c+f 0 := by
      dsimp [S,f]
      rw [zero_add,show b+c+a=a+b+c by ring,
        show b+a=a+b by ring,show c+a=a+c by ring]
      ring
    have hcube : (b+c)^3+b^3+c^3+(0:K)^3=b^2*c+b*c^2 := by
      have he := cube_polar h2 (0:K) b c
      simp only [zero_add] at he
      linear_combination he
    have h9 : (b+c)^9+b^9+c^9+(0:K)^9=b^8*c+b*c^8 := by
      have he := ninth_polar h2 (0:K) b c
      simpa only [zero_add] using he
    have hcubeT :
        traceF n (u*(b+c)^3)+traceF n (u*b^3)+
        traceF n (u*c^3)+traceF n (u*(0:K)^3)=
        traceF n (u*(b^2*c+b*c^2)) := by
      rw [← traceF_add h2,← traceF_add h2,← traceF_add h2,
        ← mul_add,← mul_add,← mul_add,hcube]
    have h9T :
        traceF n ((k⁻¹)^3*(b+c)^9)+traceF n ((k⁻¹)^3*b^9)+
        traceF n ((k⁻¹)^3*c^9)+traceF n ((k⁻¹)^3*(0:K)^9)=
        traceF n ((k⁻¹)^3*(b^8*c+b*c^8)) := by
      rw [← traceF_add h2,← traceF_add h2,← traceF_add h2,
        ← mul_add,← mul_add,← mul_add,h9]
    rw [hS]
    change (h (b+c+a)+h (b+c))+(h (b+a)+h b)+(h (c+a)+h c)+
      (h (0+a)+h 0)=_
    simp only [hf,map_add,map_zero]
    linear_combination hcubeT+e*h9T+(2*d+l b+l c)*h2
  have haddR (a b c d : K) : S a (b+c) d=S a b d+S a c d := by
    obtain ⟨u,e,he⟩ := hform a
    rw [he,he,he]
    have hsq : (b+c)^2=b^2+c^2 := square_add_char_two h2 b c
    have h8 : (b+c)^8=b^8+c^8 := pow_two_pow_add h2 3 b c
    rw [hsq,h8]
    simp only [add_mul,mul_add,traceF_add h2]
    ring
  have haddL (a b c d : K) : S (a+b) c d=S a c d+S b c d := by
    rw [hswap12 (a+b) c d,haddR,hswap12 c a d,hswap12 c b d]
  have hzero := hrigid S hswap12 hswap23 hdiag haddL hform
  apply hypothesis_Q n hn hcard k hk h hbit hker
  intro x z y
  have he := hzero x z y
  dsimp [S] at he
  linear_combination he-(h (x+y)+h x+h (z+y)+h z+h y+h 0)*h2

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.cubic_exclusion_of_trace_rigidity


/- Milestone 4: a three-index Frobenius polynomial is uniquely
   determined by its values. This replaces an explicit scalar
   extension and dual-basis construction in the cubic argument. -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 5000000 in
theorem cubic_frobenius_coefficients_zero {K : Type*} [Field K]
    [Fintype K] [CharP K 2] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (C : Fin n → Fin n → Fin n → K)
    (hzero : ∀ x y z : K,
      (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        C i j l*x^(2^i.val)*y^(2^j.val)*z^(2^l.val))=0) :
    ∀ i j l, C i j l=0 := by
  classical
  have hdeg : (2:ℕ)^(n-1) < Fintype.card K-1 := by
    rw [hcard]
    have hp : 2 ≤ (2:ℕ)^(n-1) := by
      have h := pow2_mono 1 (n-1) (by omega)
      simpa using h
    have he : (2:ℕ)^n=2^(n-1)*2 := by
      conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
    omega
  have huni (a : Fin n → K)
      (ha : ∀ x : K, (∑ i : Fin n,a i*x^(2^i.val))=0) :
      ∀ i, a i=0 := by
    intro i
    have hz := coefficient_fibers_zero (Finset.univ : Finset (Fin n))
      (fun j => (2:ℕ)^j.val) a (2^(n-1))
      (fun j _ => pow2_mono j.val (n-1) (by have := j.isLt; omega))
      hdeg (fun x _ => ha x) (2^i.val)
    have hf : (Finset.univ : Finset (Fin n)).filter
        (fun j => (2:ℕ)^j.val=2^i.val)={i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro he
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hh | hh
        · have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hh
          omega
        · have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hh
          omega
      · rintro rfl
        rfl
    rw [hf,Finset.sum_singleton] at hz
    exact hz
  have hfirst (i : Fin n) (y z : K) :
      (∑ j : Fin n,∑ l : Fin n,C i j l*y^(2^j.val)*z^(2^l.val))=0 := by
    apply huni (fun i => ∑ j : Fin n,∑ l : Fin n,C i j l*y^(2^j.val)*z^(2^l.val)) _ i
    intro x
    calc
      _ = ∑ i : Fin n,∑ j : Fin n,∑ l : Fin n,
          C i j l*x^(2^i.val)*y^(2^j.val)*z^(2^l.val) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro l hl
        ring
      _ = 0 := hzero x y z
  have hsecond (i j : Fin n) (z : K) :
      (∑ l : Fin n,C i j l*z^(2^l.val))=0 := by
    apply huni (fun j => ∑ l : Fin n,C i j l*z^(2^l.val)) _ j
    intro y
    calc
      _ = ∑ j : Fin n,∑ l : Fin n,C i j l*y^(2^j.val)*z^(2^l.val) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro l hl
        ring
      _ = 0 := hfirst i y z
  intro i j l
  exact huni (fun l => C i j l) (hsecond i j) l

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.cubic_frobenius_coefficients_zero


/- Milestone 4: expand the two classified trace contractions and
   interpolate the actual coefficient functions in the first input. -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 8000000 in
theorem cubic_trace_tensor_representation {K : Type*} [Field K]
    [Fintype K] [CharP K 2] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (S : K → K → K → K)
    (hadd : ∀ a b c d, S (a+b) c d=S a c d+S b c d)
    (hform : ∀ a : K, ∃ u e : K, ∀ b c : K,
      S a b c=traceF n (u*(b^2*c+b*c^2))+
        e*traceF n ((k⁻¹)^3*(b^8*c+b*c^8))) :
    ∃ (C : Fin n → Fin n → Fin n → K) (coeff : Fin n → K),
      (∀ x y z : K, S x y z=∑ i : Fin n,∑ j : Fin n,∑ l : Fin n,
        C i j l*x^(2^i.val)*y^(2^j.val)*z^(2^l.val)) ∧
      (∀ i : Fin n, C i i ⟨(i.val+3)%n,Nat.mod_lt _ (by omega)⟩ =
        coeff i*((k⁻¹)^3)^(2^i.val)) ∧
      (∀ i j l : Fin n, coeff i=0 → ¬ cycleAdj n j.val l.val → C i j l=0) ∧
      (∀ i j : Fin n, C i j j=0) := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hperiod (x : K) : x^(2^n)=x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  let o : Fin n := ⟨0,by omega⟩
  let J (s : ℕ) (j : Fin n) : Fin n :=
    ⟨(j.val+s)%n,Nat.mod_lt _ (by omega)⟩
  have hJ (s : ℕ) (j : Fin n) (hs : s<n) :
      (j.val+s<n ∧ (J s j).val=j.val+s) ∨
      (n ≤ j.val+s ∧ (J s j).val=j.val+s-n) :=
    sum_index_mod_cases n j.val s j.isLt hs
  have hpow (s : ℕ) (j : Fin n) (hs : s<n) (x : K) :
      x^(2^(j.val+s))=x^(2^(J s j).val) := by
    rcases hJ s j hs with ⟨_,he⟩ | ⟨hle,he⟩
    · rw [he]
    · rw [he]
      conv_lhs => rw [show j.val+s=n+(j.val+s-n) by omega,pow_add,pow_mul,hperiod]
  have hAdj (j l : Fin n) (h : l=J 1 j ∨ j=J 1 l) :
      cycleAdj n j.val l.val := by
    have hj := j.isLt
    have hl := l.isLt
    have hjc := hJ 1 j (by omega)
    have hlc := hJ 1 l (by omega)
    unfold cycleAdj
    rcases h with h | h
    · have he := congrArg Fin.val h
      omega
    · have he := congrArg Fin.val h
      omega
  have h31 (j : Fin n) :
      J 3 j≠J 1 j ∧ j≠J 1 (J 3 j) ∧ j≠J 3 (J 3 j) := by
    have hj := j.isLt
    have h3 := hJ 3 j (by omega)
    have h1 := hJ 1 j (by omega)
    have h13 := hJ 1 (J 3 j) (by omega)
    have h33 := hJ 3 (J 3 j) (by omega)
    refine ⟨?_,?_,?_⟩
    · intro he
      have he' := congrArg Fin.val he
      omega
    · intro he
      have he' := congrArg Fin.val he
      omega
    · intro he
      have he' := congrArg Fin.val he
      omega
  let W (s : ℕ) (u : K) (j l : Fin n) : K :=
    if l=J s j then u^(2^j.val) else 0
  let V (s : ℕ) (u : K) (j l : Fin n) : K := W s u j l+W s u l j
  have htrace (s : ℕ) (hs : s<n) (u y z : K) :
      traceF n (u*(y^(2^s)*z+y*z^(2^s))) =
        ∑ j : Fin n,∑ l : Fin n,V s u j l*y^(2^j.val)*z^(2^l.val) := by
    have hforward (y z : K) :
        traceF n (u*(y*z^(2^s))) =
          ∑ j : Fin n,∑ l : Fin n,W s u j l*y^(2^j.val)*z^(2^l.val) := by
      unfold traceF
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_eq_single (J s j)]
      · simp only [W,if_pos rfl,mul_pow,← pow_mul,← pow_add]
        rw [show s+j.val=j.val+s by omega,hpow s j hs z]
        ring
      · intro l hl hne
        simp [W,hne]
      · simp
    rw [mul_add,traceF_add h2]
    have ht : traceF n (u*(y^(2^s)*z))=traceF n (u*(z*y^(2^s))) := by
      rw [mul_comm (y^(2^s)) z]
    rw [ht,hforward z y,hforward y z]
    conv_lhs => lhs; rw [Finset.sum_comm]
    -- The first (transposed) sum is now indexed by y then z.
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    dsimp [V]
    ring
  choose u e he using hform
  let F (x : K) (j l : Fin n) : K :=
    V 1 (u x) j l+e x*V 3 ((k⁻¹)^3) j l
  have hF (x y z : K) :
      S x y z=∑ j : Fin n,∑ l : Fin n,F x j l*y^(2^j.val)*z^(2^l.val) := by
    rw [he x y z]
    have h1 := htrace 1 (by omega) (u x) y z
    have h3 := htrace 3 (by omega) ((k⁻¹)^3) y z
    norm_num only [Nat.reducePow] at h1 h3
    rw [h1,h3,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    dsimp [F]
    ring
  have hspecial (x : K) (j : Fin n) :
      F x j (J 3 j)=e x*((k⁻¹)^3)^(2^j.val) := by
    obtain ⟨h1,h2',h3⟩ := h31 j
    simp [F,V,W,h1,h2',h3]
  have hsupport (x : K) (j l : Fin n) (ha : ¬ cycleAdj n j.val l.val) :
      F x j l=e x*V 3 ((k⁻¹)^3) j l := by
    have h1 : l≠J 1 j := fun h => ha (hAdj j l (Or.inl h))
    have h2' : j≠J 1 l := fun h => ha (hAdj j l (Or.inr h))
    simp [F,V,W,h1,h2']
  have huni2 (A : Fin n → Fin n → K)
      (hA : ∀ y z : K, (∑ j : Fin n,∑ l : Fin n,A j l*y^(2^j.val)*z^(2^l.val))=0) :
      ∀ j l, A j l=0 := by
    let T (i j l : Fin n) : K := if i=o then A j l else 0
    have hz (x y z : K) :
        (∑ i : Fin n,∑ j : Fin n,∑ l : Fin n,
          T i j l*x^(2^i.val)*y^(2^j.val)*z^(2^l.val))=0 := by
      rw [Finset.sum_eq_single o]
      · simp only [T,if_pos rfl]
        calc
          _ = x*(∑ j : Fin n,∑ l : Fin n,A j l*y^(2^j.val)*z^(2^l.val)) := by
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            apply Finset.sum_congr rfl
            intro l hl
            change A j l*x^(2^0)*y^(2^j.val)*z^(2^l.val)=_
            simp only [pow_zero,pow_one]
            ring
          _ = 0 := by rw [hA,mul_zero]
      · intro i hi hne
        simp [T,hne]
      · simp
    have hh := cubic_frobenius_coefficients_zero n hn hcard T hz
    intro j l
    simpa [T] using hh o j l
  have hFadd (x y : K) (j l : Fin n) :
      F (x+y) j l=F x j l+F y j l := by
    have hz (b c : K) :
        (∑ j : Fin n,∑ l : Fin n,
          (F (x+y) j l-F x j l-F y j l)*b^(2^j.val)*c^(2^l.val))=0 := by
      simp only [sub_mul,Finset.sum_sub_distrib,← hF]
      rw [hadd]
      ring
    have hh := huni2 (fun j l => F (x+y) j l-F x j l-F y j l) hz j l
    linear_combination hh
  let G (j l : Fin n) : K →+ K :=
    { toFun := fun x => F x j l
      map_zero' := by
        have he := hFadd 0 0 j l
        simp only [zero_add] at he
        linear_combination -he
      map_add' := fun x y => hFadd x y j l }
  have hex (j l : Fin n) := quadratic_linearized_representation n hn hcard (G j l)
  choose A hA using hex
  let C (i j l : Fin n) := A j l i
  have hC (x : K) (j l : Fin n) :
      F x j l=∑ i : Fin n,C i j l*x^(2^i.val) := hA j l x
  have hw (j : Fin n) : ((k⁻¹)^3)^(2^j.val)≠0 :=
    pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hk))
  let coeff (i : Fin n) : K := C i o (J 3 o)/((k⁻¹)^3)^(2^o.val)
  have heRep (x : K) : e x=∑ i : Fin n,coeff i*x^(2^i.val) := by
    have hh := hC x o (J 3 o)
    rw [hspecial] at hh
    apply (mul_right_cancel₀ (hw o))
    rw [hh,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [coeff]
    calc
      _ = (C i o (J 3 o)/((k⁻¹)^3)^(2^o.val)*((k⁻¹)^3)^(2^o.val))*x^(2^i.val) := by
        rw [div_mul_cancel₀ _ (hw o)]
      _ = _ := by ring
  have huni1 (a : Fin n → K)
      (ha : ∀ x : K, (∑ i : Fin n,a i*x^(2^i.val))=0) :
      ∀ i, a i=0 := by
    let T (i j : Fin n) : K := if j=o then a i else 0
    have hz (x y : K) :
        (∑ i : Fin n,∑ j : Fin n,T i j*x^(2^i.val)*y^(2^j.val))=0 := by
      calc
        _ = (∑ i : Fin n,a i*x^(2^i.val))*y^(2^o.val) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_eq_single o]
          · simp [T]
          · intro j hj hne
            simp [T,hne]
          · simp
        _ = 0 := by rw [ha,zero_mul]
    intro i
    simpa [T] using huni2 T hz i o
  have hspecialC (i j : Fin n) :
      C i j (J 3 j)=coeff i*((k⁻¹)^3)^(2^j.val) := by
    have hz (x : K) :
        (∑ i : Fin n,(C i j (J 3 j)-coeff i*((k⁻¹)^3)^(2^j.val))*x^(2^i.val))=0 := by
      rw [← sub_self (F x j (J 3 j))]
      conv_rhs => lhs; rw [hC]
      conv_rhs => rhs; rw [hspecial,heRep,Finset.sum_mul]
      simp only [sub_mul,Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro l hl
      ring
    exact sub_eq_zero.mp (huni1 _ hz i)
  have hsupportC (i j l : Fin n) (ha : ¬ cycleAdj n j.val l.val) :
      C i j l=coeff i*V 3 ((k⁻¹)^3) j l := by
    have hz (x : K) :
        (∑ i : Fin n,(C i j l-coeff i*V 3 ((k⁻¹)^3) j l)*x^(2^i.val))=0 := by
      rw [← sub_self (F x j l)]
      conv_rhs => lhs; rw [hC]
      conv_rhs => rhs; rw [hsupport x j l ha,heRep,Finset.sum_mul]
      simp only [sub_mul,Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      ring
    exact sub_eq_zero.mp (huni1 _ hz i)
  have hdiagC (i j : Fin n) : C i j j=0 := by
    apply huni1 (fun i => C i j j) _ i
    intro x
    rw [← hC]
    dsimp [F,V]
    linear_combination (W 1 (u x) j j+e x*W 3 ((k⁻¹)^3) j j)*h2
  refine ⟨C,coeff,?_,?_,?_,hdiagC⟩
  · intro x y z
    rw [hF]
    simp only [hC,Finset.sum_mul]
    calc
      _ = ∑ j : Fin n,∑ i : Fin n,∑ l : Fin n,
          C i j l*x^(2^i.val)*y^(2^j.val)*z^(2^l.val) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  · intro i
    exact hspecialC i i
  · intro i j l hc ha
    rw [hsupportC i j l ha,hc,zero_mul]

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.cubic_trace_tensor_representation


/- Milestone 4 endpoint: use coordinate uniqueness to transport
   permutation symmetry and apply the audited cycle obstruction. -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 5000000 in
theorem cubic_trace_rigidity {K : Type*} [Field K]
    [Fintype K] [CharP K 2] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (S : K → K → K → K)
    (hs12 : ∀ a b c, S a b c=S b a c)
    (hs23 : ∀ a b c, S a b c=S a c b)
    (hdiag : ∀ a b, S a a b=0)
    (hadd : ∀ a b c d, S (a+b) c d=S a c d+S b c d)
    (hform : ∀ a : K, ∃ u e : K, ∀ b c : K,
      S a b c=traceF n (u*(b^2*c+b*c^2))+
        e*traceF n ((k⁻¹)^3*(b^8*c+b*c^8))) :
    ∀ x y z, S x y z=0 := by
  classical
  obtain ⟨C,coeff,hC,hspecial,hsupport,hd⟩ :=
    cubic_trace_tensor_representation n hn hcard k hk S hadd hform
  have hswap12 (i j l : Fin n) : C i j l=C j i l := by
    apply sub_eq_zero.mp
    apply cubic_frobenius_coefficients_zero n hn hcard
      (fun i j l => C i j l-C j i l) _ i j l
    intro x y z
    have he :
        (∑ i : Fin n,∑ j : Fin n,∑ l : Fin n,
          C j i l*x^(2^i.val)*y^(2^j.val)*z^(2^l.val))=S y x z := by
      rw [hC y x z,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro l hl
      ring
    simp only [sub_mul,Finset.sum_sub_distrib,← hC,he,hs12 x y z,sub_self]
  have hswap23 (i j l : Fin n) : C i j l=C i l j := by
    apply sub_eq_zero.mp
    apply cubic_frobenius_coefficients_zero n hn hcard
      (fun i j l => C i j l-C i l j) _ i j l
    intro x y z
    have he :
        (∑ i : Fin n,∑ j : Fin n,∑ l : Fin n,
          C i l j*x^(2^i.val)*y^(2^j.val)*z^(2^l.val))=S x z y := by
      rw [hC x z y]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro l hl
      ring
    simp only [sub_mul,Finset.sum_sub_distrib,← hC,he,hs23 x y z,sub_self]
  have hdiagC (i j : Fin n) : C i i j=0 := by
    rw [hswap23 i i j,hswap12 i j i]
    exact hd j i
  let jump (i : Fin n) : Fin n := ⟨(i.val+3)%n,Nat.mod_lt _ (by omega)⟩
  have hw (i : Fin n) : ((k⁻¹)^3)^(2^i.val)≠0 :=
    pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hk))
  have hz := cubic_annihilation
    (fun i j : Fin n => cycleAdj n i.val j.val) jump
    (fun i => ((k⁻¹)^3)^(2^i.val)) coeff C hw hdiagC hswap12 hswap23
    hspecial hsupport
    (fun i j l => cycle_triangle_free n i.val j.val l.val (by omega) i.isLt j.isLt l.isLt)
  intro x y z
  rw [hC]
  simp [hz]

theorem paper001_classification {K : Type*} [Field K]
    [Fintype K] [CharP K 2] : paper001Target K := by
  apply paper001_of_cubic_exclusion
  intro n hn hcard k hk h hbit hker hdiff
  exact cubic_exclusion_of_trace_rigidity n hn hcard k hk
    (cubic_trace_rigidity n hn hcard k hk) h hbit hker hdiff

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.cubic_trace_rigidity
#print axioms HackingMath.CoefficientBridge.paper001_classification


/- Paper 001: connect the verified kernel classification to the
   actual APN derivative-collision condition, not an assumed switch
   criterion. In characteristic two every derivative already has
   the pair x, x+a in its fiber, so this condition is APN. -/
namespace HackingMath.CoefficientBridge

def apnCollision {K : Type*} [Field K] (F : K → K) : Prop :=
  ∀ a x y : K, a ≠ 0 →
    F (x+a)+F x=F (y+a)+F y → y=x ∨ y=x+a

theorem scalar_cube_apn_iff_kernel {K : Type*} [Field K] [CharP K 2]
    (k : K) (hk : k ≠ 0) (h : K → K) (hbit : ∀ x, bit (h x)) :
    apnCollision (fun x => x^3+k*h x) ↔ singularKernel k h := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  let F (x : K) := x^3+k*h x
  let D (x a b : K) := h (x+a+b)+h (x+a)+h (x+b)+h x
  have hbitAdd (u v : K) (hu : bit u) (hv : bit v) : bit (u+v) := by
    rcases hu with he | he <;> rcases hv with hf | hf <;> rw [he,hf]
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl (by linear_combination h2)
  have hDbit (x a b : K) : bit (D x a b) :=
    hbitAdd _ _ (hbitAdd _ _ (hbitAdd _ _ (hbit (x+a+b)) (hbit (x+a))) (hbit (x+b))) (hbit x)
  have hsecond (x a b : K) :
      F (x+a+b)+F (x+a)+F (x+b)+F x=a*b*(a+b)+k*D x a b := by
    have he := cube_polar h2 x a b
    dsimp [F,D]
    linear_combination he
  have hcollision (x a b : K) :
      F (x+a)+F x=F (x+b+a)+F (x+b) ↔
        F (x+a+b)+F (x+a)+F (x+b)+F x=0 := by
    rw [show x+b+a=x+a+b by ring]
    constructor
    · intro he
      linear_combination he+(F (x+a+b)+F (x+b))*h2
    · intro he
      linear_combination he-(F (x+a+b)+F (x+b))*h2
  change apnCollision F ↔ singularKernel k h
  constructor
  · intro hAPN x a b hab
    have ha : a ≠ 0 := by
      intro he
      rw [he,zero_mul,zero_mul] at hab
      exact hk hab.symm
    have hb : b ≠ 0 := by
      intro he
      rw [he,mul_zero,zero_mul] at hab
      exact hk hab.symm
    have hsum : a+b ≠ 0 := by
      intro he
      rw [he,mul_zero] at hab
      exact hk hab.symm
    change D x a b=0
    rcases hDbit x a b with he | he
    · exact he
    · have hz : F (x+a+b)+F (x+a)+F (x+b)+F x=0 := by
        rw [hsecond,hab,he,mul_one]
        linear_combination k*h2
      rcases hAPN a x (x+b) ha ((hcollision x a b).mpr hz) with hf | hf
      · exact False.elim (hb (by linear_combination hf))
      · have he' : a+b=0 := by linear_combination hf+a*h2
        exact False.elim (hsum he')
  · intro hker a x y ha he
    by_contra hne
    have hxy : y ≠ x := fun hf => hne (Or.inl hf)
    have hxa : y ≠ x+a := fun hf => hne (Or.inr hf)
    let b := y-x
    have hy : x+b=y := by dsimp [b]; ring
    have hb : b ≠ 0 := sub_ne_zero.mpr hxy
    have hsum : a+b ≠ 0 := by
      intro hf
      apply hxa
      dsimp [b] at hf
      linear_combination hf-a*h2
    have hprod : a*b*(a+b) ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hsum
    have hc : F (x+a)+F x=F (x+b+a)+F (x+b) := by rw [hy]; exact he
    have hz := (hcollision x a b).mp hc
    rw [hsecond] at hz
    rcases hDbit x a b with hd | hd
    · rw [hd,mul_zero,add_zero] at hz
      exact hprod hz
    · have hab : a*b*(a+b)=k := by
        rw [hd,mul_one] at hz
        linear_combination hz-k*h2
      have hzero : D x a b=0 := hker x a b hab
      rw [hd] at hzero
      exact one_ne_zero hzero

theorem paper001_apn_classification {K : Type*} [Field K]
    [Fintype K] [CharP K 2] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k ≠ 0)
    (h : K → K) (hbit : ∀ x, bit (h x)) :
    apnCollision (fun x => x^3+k*h x) ↔ classified n k h :=
  (scalar_cube_apn_iff_kernel k hk h hbit).trans
    (paper001_classification n hn hcard k hk h hbit)

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.scalar_cube_apn_iff_kernel
#print axioms HackingMath.CoefficientBridge.paper001_apn_classification


/- Dimension/counting: prove that the displayed family has no
   redundant parameters. The four linearized polar exponents are
   distinct for n >= 7. -/
namespace HackingMath.CoefficientBridge

set_option maxHeartbeats 5000000 in
theorem cube_ninth_polar_independent {K : Type*} [Field K]
    [Fintype K] [CharP K 2] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (c e : K)
    (hz : ∀ x y : K, traceF n (c*(x^2*y+x*y^2))+
      e*traceF n ((k⁻¹)^3*(x^8*y+x*y^8))=0) :
    c=0 ∧ e=0 := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hperiod (x : K) : x^(2^n)=x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have hshift (m : ℕ) (z : K) : traceF n (z^(2^m))=traceF n z := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,pow_mul,traceF_square n hperiod,ih]
  have htrace0 : traceF n (0:K)=0 := by simp [traceF]
  let w : K := (k⁻¹)^3
  have hw : w≠0 := pow_ne_zero _ (inv_ne_zero hk)
  have hrotate (s : ℕ) (hs : s≤n) (u x y : K) :
      traceF n (u*(x*y^(2^s))) =
        traceF n (y*(u^(2^(n-s))*x^(2^(n-s)))) := by
    have hy : (y^(2^s))^(2^(n-s))=y := by
      rw [← pow_mul,← pow_add,show s+(n-s)=n by omega,hperiod]
    calc
      _ = traceF n ((u*(x*y^(2^s)))^(2^(n-s))) := (hshift _ _).symm
      _ = _ := by rw [mul_pow,mul_pow,hy]; congr 1; ring
  have htraceScale (u v : K) (hv : bit v) :
      v*traceF n u=traceF n (v*u) := by
    rcases hv with he | he <;> rw [he] <;> simp [htrace0]
  have htraceScaleAny (u v : K) (hv : bit v) :
      traceF n (v*u)=v*traceF n u := (htraceScale u v hv).symm
  -- e is not assumed binary here. Recover its bit property from
  -- one nonzero ninth polar value, or use the stronger trace
  -- independence argument below by first splitting on e.
  have hp9 (x y : K) :
      traceF n (w*(x^8*y+x*y^8)) =
        traceF n (y*(w*x^8+w^(2^(n-3))*x^(2^(n-3)))) := by
    have he := hrotate 3 (by omega) w x y
    norm_num only [Nat.reducePow] at he
    rw [mul_add,traceF_add h2,he,mul_add,traceF_add h2]
    congr 1
    congr 1
    ring
  have hp3 (x y : K) :
      traceF n (c*(x^2*y+x*y^2)) =
        traceF n (y*(c*x^2+c^(2^(n-1))*x^(2^(n-1)))) := by
    have he := hrotate 1 (by omega) c x y
    norm_num only [Nat.reducePow] at he
    rw [mul_add,traceF_add h2,he,mul_add,traceF_add h2]
    congr 1
    congr 1
    ring
  obtain ⟨v,hv⟩ := traceF_has_one h2 n (by omega) hcard hperiod
  have hvan (A : K) (hA : ∀ y : K, traceF n (y*A)=0) : A=0 := by
    by_contra hne
    have he := hA (v/A)
    rw [div_mul_cancel₀ _ hne,hv] at he
    exact one_ne_zero he
  have hdeg : (2:ℕ)^(n-1) < Fintype.card K-1 := by
    rw [hcard]
    have hp : 2 ≤ (2:ℕ)^(n-1) := by
      have h := pow2_mono 1 (n-1) (by omega)
      simpa using h
    have he : (2:ℕ)^n=2^(n-1)*2 := by
      conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
    omega
  have huni (a : Fin n → K)
      (ha : ∀ x : K, (∑ i : Fin n,a i*x^(2^i.val))=0) :
      ∀ i, a i=0 := by
    intro i
    have hz' := coefficient_fibers_zero (Finset.univ : Finset (Fin n))
      (fun j => (2:ℕ)^j.val) a (2^(n-1))
      (fun j _ => pow2_mono j.val (n-1) (by have := j.isLt; omega))
      hdeg (fun x _ => ha x) (2^i.val)
    have hf : (Finset.univ : Finset (Fin n)).filter
        (fun j => (2:ℕ)^j.val=2^i.val)={i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro he
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hh | hh
        · have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hh
          omega
        · have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hh
          omega
      · rintro rfl
        rfl
    rw [hf,Finset.sum_singleton] at hz'
    exact hz'
  let i1 : Fin n := ⟨1,by omega⟩
  let i3 : Fin n := ⟨3,by omega⟩
  let j1 : Fin n := ⟨n-1,by omega⟩
  let j3 : Fin n := ⟨n-3,by omega⟩
  have h13 : i1≠i3 := by intro h; have := congrArg Fin.val h; change 1=3 at this; omega
  have h1j1 : i1≠j1 := by intro h; have := congrArg Fin.val h; change 1=n-1 at this; omega
  have h1j3 : i1≠j3 := by intro h; have := congrArg Fin.val h; change 1=n-3 at this; omega
  have h3j1 : i3≠j1 := by intro h; have := congrArg Fin.val h; change 3=n-1 at this; omega
  have h3j3 : i3≠j3 := by intro h; have := congrArg Fin.val h; change 3=n-3 at this; omega
  have hsingle (j : Fin n) (d x : K) :
      (∑ i : Fin n,(if i=j then d else 0)*x^(2^i.val))=d*x^(2^j.val) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne; simp [hne]
    · simp
  have h9nonzero : ∃ x y : K, traceF n (w*(x^8*y+x*y^8))=1 := by
    by_contra hnone
    have hzero (x y : K) : traceF n (w*(x^8*y+x*y^8))=0 := by
      rcases traceF_bit h2 n hperiod (w*(x^8*y+x*y^8)) with he | he
      · exact he
      · exact False.elim (hnone ⟨x,y,he⟩)
    let A (i : Fin n) : K := (if i=i3 then w else 0)+(if i=j3 then w^(2^(n-3)) else 0)
    have hA (x : K) : (∑ i : Fin n,A i*x^(2^i.val))=0 := by
      dsimp [A]
      simp only [add_mul,Finset.sum_add_distrib,hsingle]
      change w*x^8+w^(2^(n-3))*x^(2^(n-3))=0
      apply hvan
      intro y
      rw [← hp9]
      exact hzero x y
    have he := huni A hA i3
    simp [A,h3j3] at he
    exact hw he
  obtain ⟨x,y,hxy⟩ := h9nonzero
  have hebit : bit e := by
    have he := hz x y
    change traceF n (c*(x^2*y+x*y^2))+e*traceF n (w*(x^8*y+x*y^8))=0 at he
    rw [hxy,mul_one] at he
    have hh : e=traceF n (c*(x^2*y+x*y^2)) := by
      linear_combination he-traceF n (c*(x^2*y+x*y^2))*h2
    rw [hh]
    exact traceF_bit h2 n hperiod _
  let A (i : Fin n) : K :=
    ((if i=i1 then c else 0)+(if i=j1 then c^(2^(n-1)) else 0))+
    ((if i=i3 then e*w else 0)+(if i=j3 then e*w^(2^(n-3)) else 0))
  have hA (x : K) : (∑ i : Fin n,A i*x^(2^i.val))=0 := by
    dsimp [A]
    simp only [add_mul,Finset.sum_add_distrib,hsingle]
    change (c*x^2+c^(2^(n-1))*x^(2^(n-1)))+
      (e*w*x^8+e*w^(2^(n-3))*x^(2^(n-3)))=0
    apply hvan
    intro y
    have he := hz x y
    change traceF n (c*(x^2*y+x*y^2))+e*traceF n (w*(x^8*y+x*y^8))=0 at he
    rw [hp3,hp9,htraceScale _ e hebit] at he
    rw [← traceF_add h2] at he
    convert he using 1 <;> ring
  have hc := huni A hA i1
  have he := huni A hA i3
  simp [A,h1j1,h13,h1j3] at hc
  simp [A,h13.symm,h3j1,h3j3] at he
  exact ⟨hc,(mul_eq_zero.mp he).resolve_right hw⟩

end HackingMath.CoefficientBridge

#print axioms HackingMath.CoefficientBridge.cube_ninth_polar_independent
