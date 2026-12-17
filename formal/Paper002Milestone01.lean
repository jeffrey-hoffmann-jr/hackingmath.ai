import Paper001Draft
import Paper001CoefficientBridge

/- Paper 002 v0.17, Sections 1–2: exact observation semantics and reference
   expansion. This is a staged candidate, not a proof of Theorems 1–3. -/
namespace HackingMath.Paper002
open HackingMath
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharP K 2]

def bitSign (x : K) : ℤ := by
  classical
  exact if x = 0 then 1 else -1

def secondDifference {V : Type*} [AddCommGroup V]
    (P : V → K) (u v z : V) : K :=
  P (z+u+v)+P (z+u)+P (z+v)+P z

def signedCorrelation {V : Type*} [AddCommGroup V] [Fintype V]
    (P : V → K) (u v : V) : ℤ :=
  ∑ z : V, bitSign (secondDifference P u v z)

theorem bit_add (a b : K) (ha : bit a) (hb : bit b) : bit (a+b) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  rcases ha with he | he <;> rcases hb with hf | hf <;> rw [he,hf]
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)
  · exact Or.inr (by simp)
  · exact Or.inl (by linear_combination h2)

theorem secondDifference_bit {V : Type*} [AddCommGroup V]
    (P : V → K) (hP : ∀ z, bit (P z)) (u v z : V) :
    bit (secondDifference P u v z) :=
  bit_add _ _ (bit_add _ _ (bit_add _ _ (hP _) (hP _)) (hP _)) (hP _)

theorem secondDifference_add {V : Type*} [AddCommGroup V]
    (P Q : V → K) (u v z : V) :
    secondDifference (fun x => P x+Q x) u v z =
      secondDifference P u v z+secondDifference Q u v z := by
  unfold secondDifference
  ring

theorem secondDifference_swap {V : Type*} [AddCommGroup V]
    (P : V → K) (u v z : V) :
    secondDifference P u v z=secondDifference P v u z := by
  unfold secondDifference
  rw [show z+u+v=z+v+u by abel]
  ring

theorem bitSign_add_one (a : K) (ha : bit a) :
    bitSign (a+1) = -bitSign a := by
  have h2 : (1:K)+1=0 := by
    have h : (2:K)=0 := CharP.cast_eq_zero K 2
    linear_combination h
  rcases ha with h | h
  · rw [h,zero_add]
    simp [bitSign]
  · rw [h,h2]
    simp [bitSign]

theorem signedCorrelation_pos_iff {V : Type*} [AddCommGroup V] [Fintype V]
    (P : V → K) (u v : V) :
    signedCorrelation P u v = (Fintype.card V : ℤ) ↔
      ∀ z, secondDifference P u v z=0 := by
  classical
  constructor
  · intro he z
    by_contra hz
    have hlt :
        (∑ x : V, bitSign (secondDifference P u v x)) <
          ∑ _x : V, (1:ℤ) := by
      apply Finset.sum_lt_sum
      · intro x hx
        by_cases h : secondDifference P u v x=0 <;> simp [bitSign,h]
      · exact ⟨z,Finset.mem_univ z,by simp [bitSign,hz]⟩
    simpa [signedCorrelation,he] using hlt
  · intro h
    simp [signedCorrelation,bitSign,h]

theorem signedCorrelation_neg_iff {V : Type*} [AddCommGroup V] [Fintype V]
    (P : V → K) (hP : ∀ z, bit (P z)) (u v : V) :
    signedCorrelation P u v = -(Fintype.card V : ℤ) ↔
      ∀ z, secondDifference P u v z=1 := by
  classical
  constructor
  · intro he z
    rcases secondDifference_bit P hP u v z with hz | hz
    · exfalso
      have hlt :
          (∑ _x : V, (-1:ℤ)) <
            ∑ x : V, bitSign (secondDifference P u v x) := by
        apply Finset.sum_lt_sum
        · intro x hx
          by_cases h : secondDifference P u v x=0 <;> simp [bitSign,h]
        · exact ⟨z,Finset.mem_univ z,by simp [bitSign,hz]⟩
      have hsum : (∑ _x : V, (-1:ℤ)) = -(Fintype.card V : ℤ) := by simp
      rw [hsum,← signedCorrelation,he] at hlt
      exact (lt_irrefl _ hlt)
    · exact hz
  · intro h
    simp [signedCorrelation,bitSign,h]

theorem signedCorrelation_const_shift {V : Type*} [AddCommGroup V] [Fintype V]
    (P Q : V → K) (hP : ∀ z, bit (P z)) (u v : V) (c : K)
    (hc : bit c) (hQ : ∀ z, secondDifference Q u v z=c) :
    signedCorrelation (fun z => P z+Q z) u v =
      bitSign c * signedCorrelation P u v := by
  classical
  unfold signedCorrelation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [secondDifference_add,hQ]
  rcases hc with hc | hc
  · simp [hc,bitSign]
  · rw [hc,bitSign_add_one _ (secondDifference_bit P hP u v z)]
    simp [bitSign]

-- Trace pairing represents the dual of the one-dimensional quotient.
def traceDual (n : ℕ) (k : K) : AddSubgroup K where
  carrier := {y | traceF n (y*k)=0}
  zero_mem' := by simp [traceF]
  add_mem' := by
    intro a b ha hb
    change traceF n (a*k)=0 at ha
    change traceF n (b*k)=0 at hb
    change traceF n ((a+b)*k)=0
    rw [add_mul,traceF_add (CharP.cast_eq_zero K 2),ha,hb,add_zero]
  neg_mem' := by
    intro a ha
    change traceF n (a*k)=0 at ha
    change traceF n ((-a)*k)=0
    have h : -a=a := by
      have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
      linear_combination -a*h2
    rw [h,ha]

def referenceLift (n : ℕ) (k : K) (z : K × traceDual n k) : K :=
  traceF n ((z.2 : K)*z.1^3)

theorem referenceLift_bit [Fintype K] (n : ℕ)
    (hcard : Fintype.card K=2^n) (k : K) (z : K × traceDual n k) :
    bit (referenceLift n k z) := by
  apply traceF_bit (CharP.cast_eq_zero K 2) n
  intro x
  rw [← hcard]
  exact FiniteField.pow_card x

theorem reference_second_expansion (n : ℕ) (k : K)
    (x a b : K) (y c d : traceDual n k) :
    secondDifference (referenceLift n k) (a,c) (b,d) (x,y) =
      traceF n ((y:K)*(a*b*(a+b)) +
        (c:K)*((x+a+b)^3+(x+a)^3) +
        (d:K)*((x+a+b)^3+(x+b)^3)) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  change traceF n (((y:K)+(c:K)+(d:K))*(x+a+b)^3) +
      traceF n (((y:K)+(c:K))*(x+a)^3) +
      traceF n (((y:K)+(d:K))*(x+b)^3) +
      traceF n ((y:K)*x^3) = _
  rw [← traceF_add h2,← traceF_add h2,← traceF_add h2]
  apply congrArg (traceF n)
  linear_combination (y:K)*cube_polar h2 x a b

theorem pure_x_singular_offset [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (h : K → K) (hbit : ∀ x, bit (h x)) :
    (∀ x a b, a*b*(a+b)=k →
      secondDifference (fun z : K × traceDual n k => h z.1)
        (a,0) (b,0) (x,0)=0) ↔ classified n k h := by
  change singularKernel k h ↔ classified n k h
  exact CoefficientBridge.paper001_classification n hn hcard k hk h hbit

end
end HackingMath.Paper002

#print axioms HackingMath.Paper002.bit_add
#print axioms HackingMath.Paper002.secondDifference_bit
#print axioms HackingMath.Paper002.secondDifference_add
#print axioms HackingMath.Paper002.secondDifference_swap
#print axioms HackingMath.Paper002.bitSign_add_one
#print axioms HackingMath.Paper002.signedCorrelation_pos_iff
#print axioms HackingMath.Paper002.signedCorrelation_neg_iff
#print axioms HackingMath.Paper002.signedCorrelation_const_shift
#print axioms HackingMath.Paper002.traceDual
#print axioms HackingMath.Paper002.referenceLift_bit
#print axioms HackingMath.Paper002.reference_second_expansion
#print axioms HackingMath.Paper002.pure_x_singular_offset
