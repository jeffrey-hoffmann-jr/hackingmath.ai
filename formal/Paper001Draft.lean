import Mathlib

/-!
  UNCOMPILED SOURCE DRAFT from Experiment 047.
  The target is a definition, not a theorem. Compilation certifies only
  component lemmas, not the Paper 001 classification.
-/
namespace HackingMath

section Algebra
variable {K : Type*} [CommRing K]

theorem cube_polar (h2 : (2 : K) = 0) (x a b : K) :
    (x+a+b)^3 + (x+a)^3 + (x+b)^3 + x^3 = a*b*(a+b) := by
  have h : (x+a+b)^3 + (x+a)^3 + (x+b)^3 + x^3 - a*b*(a+b) =
      2 * (a^3 + a^2*b + 3*a^2*x + a*b^2 + 3*a*b*x + 3*a*x^2 +
           b^3 + 3*b^2*x + 3*b*x^2 + 2*x^3) := by ring
  rw [h2, zero_mul] at h
  exact sub_eq_zero.mp h

theorem eighth_telescope (h2 : (2 : K) = 0) (t : K) :
    t^8 + t = (t^2+t) + (t^2+t)^2 + (t^2+t)^4 := by
  have h : t^8 + t - ((t^2+t) + (t^2+t)^2 + (t^2+t)^4) =
      2 * (-(2*t^7 + 3*t^6 + 2*t^5 + t^4 + t^3 + t^2)) := by ring
  rw [h2, zero_mul] at h
  exact sub_eq_zero.mp h

theorem coboundary_trace_zero (h2 : (2 : K) = 0) (tr : K → K)
    (hadd : ∀ u v, tr (u+v) = tr u + tr v)
    (hsq : ∀ u, tr (u^2) = tr u) (v : K) : tr (v^2+v) = 0 := by
  rw [hadd, hsq]
  rw [← two_mul, h2, zero_mul]

end Algebra

section Rational
variable {K : Type*} [Field K]

theorem ninth_coboundary (h2 : (2 : K) = 0) (t z : K)
    (hz : z = t^2+t) (hn : z ≠ 0) :
    (t^8+t)/z^3 = (z⁻¹^2 + z⁻¹) + (t^2+t) := by
  calc
    (t^8+t)/z^3 = (z+z^2+z^4)/z^3 := by rw [eighth_telescope h2 t, ← hz]
    _ = z⁻¹^2 + z⁻¹ + z := by field_simp [hn] <;> ring
    _ = (z⁻¹^2 + z⁻¹) + (t^2+t) := by rw [← hz]

theorem ninth_coboundary_square (h2 : (2 : K) = 0) (t z : K)
    (hz : z = t^2+t) (hn : z ≠ 0) :
    (t^8+t)/z^3 = (z⁻¹+t)^2+(z⁻¹+t) := by
  rw [ninth_coboundary h2 t z hz hn]
  have h : (z⁻¹+t)^2+(z⁻¹+t) = z⁻¹^2+z⁻¹+(t^2+t)+2*(z⁻¹*t) := by ring
  rw [h2, zero_mul, add_zero] at h
  exact h.symm
end Rational

-- Conditional coordinate lemma: the support and diagonal premises are
-- NOT yet derived from the actual Boolean derivatives in Lean.
theorem cubic_annihilation {I K : Type*} [Field K]
    (adj : I → I → Prop) (jump : I → I) (w coeff : I → K)
    (C : I → I → I → K)
    (hw : ∀ i, w i ≠ 0)
    (hDiag : ∀ i j, C i i j = 0)
    (hSwap12 : ∀ i j k, C i j k = C j i k)
    (hSwap23 : ∀ i j k, C i j k = C i k j)
    (hSpecial : ∀ i, C i i (jump i) = coeff i * w i)
    (hSupport : ∀ i j k, coeff i = 0 → ¬ adj j k → C i j k = 0)
    (hTriangle : ∀ i j k, ¬ (adj i j ∧ adj j k ∧ adj i k)) :
    ∀ i j k, C i j k = 0 := by
  classical
  have hl : ∀ i, coeff i = 0 := by
    intro i
    have h := hSpecial i
    rw [hDiag] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (hw i)
  intro i j k
  by_contra hn
  have hjk : adj j k := by
    by_contra hj
    exact hn (hSupport i j k (hl i) hj)
  have hik : adj i k := by
    by_contra hi
    apply hn
    rw [hSwap12 i j k]
    exact hSupport j i k (hl j) hi
  have hij : adj i j := by
    by_contra hi
    apply hn
    rw [hSwap23 i j k, hSwap12 i k j]
    exact hSupport k i j (hl k) hi
  exact hTriangle i j k ⟨hij, hjk, hik⟩

def cycleAdj (n i j : ℕ) : Prop :=
  i+1=j ∨ j+1=i ∨ (i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n)

theorem cycle_triangle_free (n i j k : ℕ) (hn : 4 ≤ n)
    (hi : i<n) (hj : j<n) (hk : k<n) :
    ¬ (cycleAdj n i j ∧ cycleAdj n j k ∧ cycleAdj n i k) := by
  intro h
  rcases h with ⟨hij,hjk,hik⟩
  unfold cycleAdj at hij hjk hik
  omega

section Target
variable {K : Type*} [Field K]

def bit (v : K) : Prop := v = 0 ∨ v = 1

def traceF (n : ℕ) (x : K) : K :=
  (Finset.range n).sum (fun j => x^(2^j))

def singularKernel (k : K) (h : K → K) : Prop :=
  ∀ x a b, a*b*(a+b) = k → h (x+a+b)+h (x+a)+h (x+b)+h x = 0

def classified (n : ℕ) (k : K) (h : K → K) : Prop :=
  ∃ (d c e : K) (l : K →+ K), bit d ∧ bit e ∧ (∀ x, bit (l x)) ∧
    traceF n (c*k) = 0 ∧
    ∀ x, h x = d + l x + traceF n (c*x^3) + e*traceF n ((k⁻¹)^3*x^9)

-- Proposed classification only: no proof, dimension theorem or APN
-- equivalence is asserted by this definition.
def paper001Target (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ n : ℕ, 7 ≤ n → Fintype.card K = 2^n → ∀ k : K, k ≠ 0 →
    ∀ h : K → K, (∀ x, bit (h x)) →
      (singularKernel k h ↔ classified n k h)
end Target

#print axioms cube_polar
#print axioms eighth_telescope
#print axioms coboundary_trace_zero
#print axioms ninth_coboundary
#print axioms ninth_coboundary_square
#print axioms cubic_annihilation
#print axioms cycle_triangle_free

/- Experiment 049: prove the family inclusion against the actual target definitions. -/
section Inclusion
variable {K : Type*} [Field K]

theorem pow_two_pow_add (h2 : (2 : K) = 0) (n : ℕ) (a b : K) :
    (a+b)^(2^n) = a^(2^n)+b^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (2:ℕ)^(n+1) = 2^n*2 by rw [pow_succ]]
    simp only [pow_mul]
    rw [ih]
    calc
      _ = (a^(2^n))^2+(b^(2^n))^2+2*(a^(2^n)*b^(2^n)) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]

theorem traceF_add (h2 : (2 : K) = 0) (n : ℕ) (a b : K) :
    traceF n (a+b) = traceF n a + traceF n b := by
  simp only [traceF, pow_two_pow_add h2, Finset.sum_add_distrib]

theorem traceF_shift (n : ℕ) (x : K) :
    traceF n (x^2)+x = traceF n x+x^(2^n) := by
  induction n with
  | zero => simp [traceF]
  | succ n ih =>
    simp only [traceF, Finset.sum_range_succ] at ih ⊢
    rw [← pow_mul, show (2:ℕ)*2^n = 2^(n+1) by rw [pow_succ, Nat.mul_comm]]
    linear_combination ih

theorem traceF_square (n : ℕ) (hperiod : ∀ x : K, x^(2^n) = x) (x : K) :
    traceF n (x^2) = traceF n x := by
  have h := traceF_shift n x
  rw [hperiod x] at h
  exact add_right_cancel h

theorem ninth_polar (h2 : (2 : K) = 0) (x a b : K) :
    (x+a+b)^9+(x+a)^9+(x+b)^9+x^9 = a^8*b+a*b^8 := by
  have hp (u v : K) : (u+v)^8 = u^8+v^8 := pow_two_pow_add h2 3 u v
  have h9 (u : K) : u^9 = u^8*u := by ring
  calc
    _ = a^8*b+a*b^8+2*(2*x^9+x^8*a+x^8*b+a^8*x+b^8*x+a^9+b^9) := by
      simp only [h9, hp]
      ring
    _ = _ := by rw [h2, zero_mul, add_zero]

theorem ninth_singular_trace (h2 : (2 : K) = 0) (n : ℕ)
    (hperiod : ∀ x : K, x^(2^n) = x)
    (k a b : K) (hk : k ≠ 0) (hab : a*b*(a+b) = k) :
    traceF n ((k⁻¹)^3*(a^8*b+a*b^8)) = 0 := by
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul] at hab
    exact hk hab.symm
  let t := b/a
  let z := t^2+t
  have hb : b = a*t := by
    dsimp [t]
    field_simp [ha]
  have hz : a^3*z = k := by
    calc
      _ = a*b*(a+b) := by
        dsimp [z,t]
        field_simp [ha] <;> ring
      _ = k := hab
  have hn : z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hz
    exact hk hz.symm
  have hr : (k⁻¹)^3*(a^8*b+a*b^8) = (t^8+t)/z^3 := by
    rw [← hz, hb]
    field_simp [ha,hn] <;> ring
  rw [hr, ninth_coboundary_square h2 t z rfl hn]
  exact coboundary_trace_zero h2 (traceF n) (traceF_add h2 n)
    (traceF_square n hperiod) (z⁻¹+t)

theorem classified_implies_kernel_periodic (h2 : (2 : K) = 0) (n : ℕ)
    (hperiod : ∀ x : K, x^(2^n) = x)
    (k : K) (hk : k ≠ 0) (h : K → K) (hc : classified n k h) :
    singularKernel k h := by
  obtain ⟨d,c,e,l,_,_,_,hck,hh⟩ := hc
  intro x a b hab
  have hcube :
      traceF n (c*(x+a+b)^3)+traceF n (c*(x+a)^3)+
      traceF n (c*(x+b)^3)+traceF n (c*x^3) = 0 := by
    calc
      _ = traceF n (c*((x+a+b)^3+(x+a)^3+(x+b)^3+x^3)) := by
        simp only [mul_add, traceF_add h2 n]
      _ = 0 := by rw [cube_polar h2, hab, hck]
  have hninth :
      traceF n ((k⁻¹)^3*(x+a+b)^9)+traceF n ((k⁻¹)^3*(x+a)^9)+
      traceF n ((k⁻¹)^3*(x+b)^9)+traceF n ((k⁻¹)^3*x^9) = 0 := by
    calc
      _ = traceF n ((k⁻¹)^3*((x+a+b)^9+(x+a)^9+(x+b)^9+x^9)) := by
        simp only [mul_add, traceF_add h2 n]
      _ = 0 := by
        rw [ninth_polar h2]
        exact ninth_singular_trace h2 n hperiod k a b hk hab
  calc
    _ = 2*(2*d+2*l x+l a+l b) +
        (traceF n (c*(x+a+b)^3)+traceF n (c*(x+a)^3)+
         traceF n (c*(x+b)^3)+traceF n (c*x^3)) +
        e*(traceF n ((k⁻¹)^3*(x+a+b)^9)+traceF n ((k⁻¹)^3*(x+a)^9)+
           traceF n ((k⁻¹)^3*(x+b)^9)+traceF n ((k⁻¹)^3*x^9)) := by
      simp only [hh, map_add]
      ring
    _ = 0 := by rw [h2, zero_mul, hcube, hninth, mul_zero, add_zero, add_zero]

-- This is exactly the classified -> singularKernel direction of paper001Target.
-- It holds without the n >= 7 restriction used for the converse.
theorem classified_implies_kernel [Fintype K] [CharP K 2] (n : ℕ)
    (hcard : Fintype.card K = 2^n) (k : K) (hk : k ≠ 0)
    (h : K → K) (hc : classified n k h) : singularKernel k h := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  apply classified_implies_kernel_periodic h2 n _ k hk h hc
  intro x
  rw [← hcard]
  exact FiniteField.pow_card x

end Inclusion

#print axioms pow_two_pow_add
#print axioms traceF_add
#print axioms traceF_shift
#print axioms traceF_square
#print axioms ninth_polar
#print axioms ninth_singular_trace
#print axioms classified_implies_kernel_periodic
#print axioms classified_implies_kernel


/- Experiment 058: Laurent parameterization for every trace gap.
These identities do not establish the trace-zero parametrization converse
or the coefficient isolation premises. -/
section LaurentParameter
variable {K : Type*} [Field K]

theorem traceF_telescope (h2 : (2 : K) = 0) (i : ℕ) (t : K) :
    traceF i (t^2+t) = t^(2^i)+t := by
  rw [traceF_add h2]
  have hs := traceF_shift i t
  linear_combination hs + (traceF i t - t)*h2

theorem singular_gap_laurent (h2 : (2 : K) = 0) (i : ℕ)
    (k a b : K) (hk : k ≠ 0) (hab : a*b*(a+b) = k) :
    a^(2^i)*b+a*b^(2^i) = a^(2^i+1)*traceF i (k/a^3) := by
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul] at hab
    exact hk hab.symm
  let t := b/a
  have hb : b = a*t := by
    dsimp [t]
    field_simp [ha]
  have hza : a^3*(t^2+t) = k := by
    calc
      _ = a*b*(a+b) := by rw [hb]; ring
      _ = k := hab
  have hz : t^2+t = k/a^3 := by
    apply (eq_div_iff (pow_ne_zero _ ha)).2
    rw [mul_comm]
    exact hza
  calc
    _ = a^(2^i+1)*(t^(2^i)+t) := by rw [hb, mul_pow, pow_succ]; ring
    _ = _ := by rw [← traceF_telescope h2 i t, hz]

end LaurentParameter

#print axioms traceF_telescope
#print axioms singular_gap_laurent

end HackingMath
