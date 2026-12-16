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


/- Experiment 077: constructive Artin–Schreier inversion, independent of the
   quadratic classification. The trace-one witness is obtained by a polynomial
   root bound; the inverse is given by a finite telescoping sum. -/
section ArtinSchreier
variable {K : Type*} [Field K]

theorem square_add_char_two (h2 : (2:K)=0) (a b : K) :
    (a+b)^2=a^2+b^2 := by
  linear_combination (a*b)*h2

theorem traceF_sq_eval (h2 : (2:K)=0) (m : ℕ) (z : K) :
    (traceF m z)^2 = traceF m (z^2) := by
  induction m with
  | zero => simp [traceF]
  | succ m ih =>
    simp only [traceF,Finset.sum_range_succ] at ih ⊢
    rw [square_add_char_two h2, ih]
    congr 1
    rw [← pow_mul,← pow_mul,Nat.mul_comm (2^m) 2]

theorem traceF_bit (h2 : (2:K)=0) (n : ℕ)
    (hperiod : ∀ x : K, x^(2^n)=x) (z : K) :
    traceF n z = 0 ∨ traceF n z = 1 := by
  have hs : (traceF n z)^2 = traceF n z :=
    (traceF_sq_eval h2 n z).trans (traceF_square n hperiod z)
  have hprod : traceF n z * (traceF n z-1)=0 := by linear_combination hs
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

theorem traceF_has_one [Fintype K] (h2 : (2:K)=0) (n : ℕ)
    (hn : 0 < n) (hcard : Fintype.card K = 2^n)
    (hperiod : ∀ x : K, x^(2^n)=x) :
    ∃ b : K, traceF n b=1 := by
  classical
  by_contra hnone
  have hz : ∀ z : K, traceF n z=0 := by
    intro z
    rcases traceF_bit h2 n hperiod z with h | h
    · exact h
    · exact False.elim (hnone ⟨z,h⟩)
  let P : Polynomial K :=
    ∑ j ∈ Finset.range n, Polynomial.monomial (2^j) (1:K)
  have hcoeff : P.coeff 1=1 := by
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hp : 0 < (2:ℕ)^m := pow_pos (by decide) _
      have hne : (2:ℕ)^(m+1) ≠ 1 := by rw [pow_succ]; omega
      simp [Polynomial.coeff_monomial,hne,Ne.symm hne]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr hn))
  have hp : P ≠ 0 := by
    intro he
    rw [he] at hcoeff
    simpa using hcoeff
  have hd : P.natDegree ≤ 2^n-1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro r hr
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    have hjn := Finset.mem_range.mp hj
    have hpow : (2:ℕ)^j < 2^n := Nat.pow_lt_pow_right (by decide) hjn
    have hne : (2:ℕ)^j ≠ r := by omega
    simp [Polynomial.coeff_monomial,hne,Ne.symm hne]
  have hval : ∀ x ∈ (Finset.univ : Finset K), P.eval x=0 := by
    intro x hx
    simpa [P,Polynomial.eval_finsetSum,Polynomial.eval_monomial,traceF] using hz x
  have hle : P.natDegree ≤ (Finset.univ : Finset K).card := by
    simp only [Finset.card_univ,hcard]
    omega
  have hroots := P.roots_eq_of_natDegree_le_card_of_ne_zero hval hle hp
  have hb := P.card_roots'
  rw [hroots] at hb
  have hb' : Fintype.card K ≤ P.natDegree := by simpa using hb
  rw [hcard] at hb'
  have hq : 0 < (2:ℕ)^n := pow_pos (by decide) _
  have hlt : (2:ℕ)^n-1 < 2^n := Nat.sub_lt hq (by decide)
  exact (not_lt_of_ge hb') (lt_of_le_of_lt hd hlt)

noncomputable def artinWitness (b z : K) : ℕ → K
  | 0 => 0
  | m+1 => artinWitness b z m + b^(2^m)*traceF m z

theorem artinWitness_identity (h2 : (2:K)=0) (b z : K) (m : ℕ) :
    (artinWitness b z m)^2+artinWitness b z m =
      b^(2^m)*traceF m z + z*traceF m (b^2) := by
  induction m with
  | zero => simp [artinWitness,traceF]
  | succ m ih =>
    have hz : (traceF m z)^2=traceF (m+1) z+z := by
      rw [traceF_sq_eval h2]
      have he := traceF_shift m z
      have ht : traceF (m+1) z=traceF m z+z^(2^m) := by
        simp only [traceF,Finset.sum_range_succ]
      rw [ht]
      linear_combination he-z*h2
    have hb : (b^(2^m))^2=b^(2^(m+1)) := by
      rw [← pow_mul,pow_succ]
    have hb' : (b^2)^(2^m)=b^(2^(m+1)) := by
      rw [← pow_mul,pow_succ,Nat.mul_comm 2 (2^m)]
    have ht : traceF (m+1) (b^2)=traceF m (b^2)+(b^2)^(2^m) := by
      simp only [traceF,Finset.sum_range_succ]
    change (artinWitness b z m+b^(2^m)*traceF m z)^2+
      (artinWitness b z m+b^(2^m)*traceF m z) =
        b^(2^(m+1))*traceF (m+1) z+z*traceF (m+1) (b^2)
    rw [square_add_char_two h2,mul_pow,hb,hz,ht,hb']
    linear_combination ih+(b^(2^m)*traceF m z)*h2

theorem artin_schreier_trace_iff [Fintype K] [CharP K 2] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n) (z : K) :
    traceF n z=0 ↔ ∃ t : K, t^2+t=z := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hperiod : ∀ x : K, x^(2^n)=x := by
    intro x
    rw [← hcard]
    exact FiniteField.pow_card x
  constructor
  · intro hz
    obtain ⟨b,hb⟩ := traceF_has_one h2 n hn hcard hperiod
    refine ⟨artinWitness b z n,?_⟩
    rw [artinWitness_identity h2, hperiod, hz,traceF_square n hperiod,hb]
    ring
  · rintro ⟨t,rfl⟩
    rw [traceF_telescope h2,hperiod]
    linear_combination t*h2

theorem singular_pair_trace_iff [Fintype K] [CharP K 2] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n) (k a : K) (ha : a≠0) :
    traceF n (k/a^3)=0 ↔ ∃ b : K, a*b*(a+b)=k := by
  rw [artin_schreier_trace_iff n hn hcard]
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨a*t,?_⟩
    have he := (eq_div_iff (pow_ne_zero 3 ha)).mp ht
    calc
      _ = (t^2+t)*a^3 := by ring
      _ = k := he
  · rintro ⟨b,hb⟩
    refine ⟨b/a,?_⟩
    apply (eq_div_iff (pow_ne_zero 3 ha)).mpr
    calc
      _ = a*b*(a+b) := by field_simp [ha] <;> ring
      _ = k := hb

end ArtinSchreier

#print axioms square_add_char_two
#print axioms traceF_sq_eval
#print axioms traceF_bit
#print axioms traceF_has_one
#print axioms artinWitness_identity
#print axioms artin_schreier_trace_iff
#print axioms singular_pair_trace_iff


/- Experiments 078–080: expand the actual trace product and derive its
   vanishing from the singular kernel for a quadratic trace expression. -/
section TraceProductExpansion
variable {K I J : Type*} [Field K]

theorem frobenius_finset_sum_078 (h2 : (2:K)=0) (l : ℕ)
    (S : Finset I) (f : I → K) :
    (∑ j ∈ S, f j)^(2^l) = ∑ j ∈ S, (f j)^(2^l) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)]
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha, pow_two_pow_add h2, ih]

theorem trace_gap_expand_078 (h2 : (2:K)=0) (n i : ℕ) (c a z : K) :
    traceF n (c*a^(2^i+1)*traceF i z) =
      ∑ l ∈ Finset.range n, ∑ j ∈ Finset.range i,
        (c*a^(2^i+1)*z^(2^j))^(2^l) := by
  classical
  simp only [traceF, Finset.mul_sum, frobenius_finset_sum_078 h2]

theorem trace_product_distribute_078 (S : Finset I) (U : Finset J)
    (f : I → K) (g : J → K) :
    (1+∑ t ∈ U, g t)*(∑ i ∈ S, f i) =
      (∑ i ∈ S, f i)+∑ t ∈ U, ∑ i ∈ S, g t*f i := by
  rw [add_mul, one_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mul_sum]

theorem gap_term_rational_078 (c a k : K) (i j l : ℕ) :
    (c*a^(2^i+1)*(k/a^3)^(2^j))^(2^l) =
      ((c*k^(2^j))^(2^l)*a^((2^i+1)*2^l))/a^(3*2^j*2^l) := by
  simp only [div_pow, mul_pow, ← pow_mul]
  ring

noncomputable def gapTraceD_078 (n : ℕ) (c : ℕ → K) (k a : K) : K :=
  ∑ i ∈ Finset.Icc 1 (n/2), traceF n (c i*a^(2^i+1)*traceF i (k/a^3))

noncomputable def gapTerm_078 (c : ℕ → K) (k a : K) (i j l : ℕ) : K :=
  ((c i*k^(2^j))^(2^l)*a^((2^i+1)*2^l))/a^(3*2^j*2^l)

theorem gapTraceD_expand_078 (h2 : (2:K)=0) (n : ℕ) (c : ℕ → K) (k a : K) :
    gapTraceD_078 n c k a =
      ∑ i ∈ Finset.Icc 1 (n/2), ∑ l ∈ Finset.range n, ∑ j ∈ Finset.range i,
        gapTerm_078 c k a i j l := by
  unfold gapTraceD_078 gapTerm_078
  simp only [trace_gap_expand_078 h2, gap_term_rational_078]

theorem gapTraceProduct_expand_078 (h2 : (2:K)=0) (n : ℕ) (c : ℕ → K) (k a : K) :
    (1+traceF n (k/a^3))*gapTraceD_078 n c k a =
      (∑ i ∈ Finset.Icc 1 (n/2), ∑ l ∈ Finset.range n, ∑ j ∈ Finset.range i,
        gapTerm_078 c k a i j l) +
      ∑ t ∈ Finset.range n, ∑ i ∈ Finset.Icc 1 (n/2),
        ∑ l ∈ Finset.range n, ∑ j ∈ Finset.range i,
          (k/a^3)^(2^t)*gapTerm_078 c k a i j l := by
  rw [gapTraceD_expand_078 h2]
  unfold traceF
  rw [trace_product_distribute_078]
  simp only [Finset.mul_sum]

/- The polar premise is explicit; deriving it from a general quadratic
   Boolean function still requires the quadratic parametrization. -/
theorem gapTraceProduct_zero_080 [Fintype K] [CharP K 2] (n : ℕ)
    (hn : 0 < n) (hcard : Fintype.card K = 2^n)
    (c : ℕ → K) (k : K) (hk : k ≠ 0)
    (hpolar : ∀ a b : K, a*b*(a+b)=k →
      (∑ i ∈ Finset.Icc 1 (n/2),
        traceF n (c i*(a^(2^i)*b+a*b^(2^i)))) = 0)
    (a : K) (ha : a ≠ 0) :
    (1+traceF n (k/a^3))*gapTraceD_078 n c k a = 0 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hperiod : ∀ x : K, x^(2^n)=x := by
    intro x
    rw [← hcard]
    exact FiniteField.pow_card x
  rcases traceF_bit h2 n hperiod (k/a^3) with hz | hz
  · obtain ⟨b,hb⟩ := (singular_pair_trace_iff n hn hcard k a ha).mp hz
    have h := hpolar a b hb
    have he : gapTraceD_078 n c k a = 0 := by
      simpa only [gapTraceD_078, singular_gap_laurent h2 _ k a b hk hb, mul_assoc] using h
    rw [he, mul_zero]
  · rw [hz]
    have h11 : (1:K)+1=0 := by linear_combination h2
    rw [h11,zero_mul]

end TraceProductExpansion

#print axioms frobenius_finset_sum_078
#print axioms trace_gap_expand_078
#print axioms trace_product_distribute_078
#print axioms gap_term_rational_078
#print axioms gapTraceD_expand_078
#print axioms gapTraceProduct_expand_078
#print axioms gapTraceProduct_zero_080

end HackingMath
