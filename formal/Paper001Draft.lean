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
end HackingMath
