import Paper001Draft
import Paper001CoefficientBridge

/- Paper 002 v0.17, Sections 1–5. Theorems 1 and 2 for aggregate probes.
   See Paper002-plan.md for the endpoint map, audit policy and exclusions. -/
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
    change (∑ x : V, bitSign (secondDifference P u v x)) = (Fintype.card V : ℤ) at he
    have hsum : (∑ _x : V, (1:ℤ)) = (Fintype.card V : ℤ) := by simp
    rw [he,hsum] at hlt
    exact (lt_irrefl _ hlt)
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
    simp only [bitSign,one_ne_zero,if_false,neg_one_mul]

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

-- A sign-reversing translation pairs the entire finite observation domain.
theorem signedCorrelation_zero_of_flip {V : Type*} [AddCommGroup V] [Fintype V]
    (P : V → K) (u v t : V)
    (hflip : ∀ z, bitSign (secondDifference P u v (z+t)) =
      -bitSign (secondDifference P u v z)) :
    signedCorrelation P u v=0 := by
  classical
  let f : V → ℤ := fun z => bitSign (secondDifference P u v z)
  have hperm : (∑ z : V, f (z+t)) = ∑ z : V, f z :=
    Equiv.sum_comp (Equiv.addRight t) f
  have hneg : (∑ z : V, f (z+t)) = -(∑ z : V, f z) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    exact hflip z
  change (∑ z : V, f z)=0
  omega

-- Nondegeneracy of the absolute trace pairing follows from Paper 001's
-- audited trace-one witness and field multiplication by a nonzero element.
theorem trace_pairing_nonzero [Fintype K] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n)
    (a : K) (ha : a≠0) : ∃ y : K, traceF n (y*a)=1 := by
  have hperiod : ∀ x : K, x^(2^n)=x := by
    intro x
    rw [← hcard]
    exact FiniteField.pow_card x
  obtain ⟨b,hb⟩ := traceF_has_one (CharP.cast_eq_zero K 2) n hn hcard hperiod
  refine ⟨b/a,?_⟩
  rw [div_mul_cancel₀ _ ha,hb]

-- The dual hyperplane annihilates precisely the binary line 0,k.
theorem traceDual_annihilator [Fintype K] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n)
    (k s : K) (hk : k≠0) :
    (∀ y : traceDual n k, traceF n ((y:K)*s)=0) ↔ s=0 ∨ s=k := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hp : ∀ x : K, x^(2^n)=x := by
    intro x
    rw [← hcard]
    exact FiniteField.pow_card x
  constructor
  · intro h
    obtain ⟨w,hw⟩ := trace_pairing_nonzero n hn hcard k hk
    have hrel (y : K) :
        traceF n (y*s)=traceF n (y*k)*traceF n (w*s) := by
      rcases traceF_bit h2 n hp (y*k) with hy | hy
      · have hz := h ⟨y,hy⟩
        rw [hy,zero_mul]
        exact hz
      · have hmem : traceF n ((y+w)*k)=0 := by
          rw [add_mul,traceF_add h2,hy,hw]
          linear_combination h2
        have hz : traceF n ((y+w)*s)=0 := h ⟨y+w,hmem⟩
        rw [add_mul,traceF_add h2] at hz
        rw [hy,one_mul]
        linear_combination hz-traceF n (w*s)*h2
    rcases traceF_bit h2 n hp (w*s) with hs | hs
    · left
      by_contra hne
      obtain ⟨y,hy⟩ := trace_pairing_nonzero n hn hcard s hne
      have he := hrel y
      rw [hs,mul_zero,hy] at he
      exact one_ne_zero he
    · right
      by_contra hne
      have hsk : s+k≠0 := by
        intro he
        apply hne
        linear_combination he-k*h2
      obtain ⟨y,hy⟩ := trace_pairing_nonzero n hn hcard (s+k) hsk
      have he := hrel y
      rw [hs,mul_one] at he
      rw [mul_add,traceF_add h2,he] at hy
      have hz : traceF n (y*k)+traceF n (y*k)=0 := by
        linear_combination traceF n (y*k)*h2
      rw [hz] at hy
      exact zero_ne_one hy
  · rintro (rfl | rfl) y
    · simp [traceF]
    · exact y.property

theorem traceDual_separates [Fintype K] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n)
    (k s : K) (hk : k≠0) (hs0 : s≠0) (hsk : s≠k) :
    ∃ y : traceDual n k, traceF n ((y:K)*s)=1 := by
  classical
  have hp : ∀ x : K, x^(2^n)=x := by
    intro x
    rw [← hcard]
    exact FiniteField.pow_card x
  by_contra hnone
  have hz : ∀ y : traceDual n k, traceF n ((y:K)*s)=0 := by
    intro y
    rcases traceF_bit (CharP.cast_eq_zero K 2) n hp ((y:K)*s) with he | he
    · exact he
    · exact False.elim (hnone ⟨y,he⟩)
  rcases (traceDual_annihilator n hn hcard k s hk).mp hz with he | he
  · exact hs0 he
  · exact hsk he

-- Translation in the dual coordinate changes the reference second difference
-- by exactly the trace of the cube polar, independently of the basepoint.
theorem reference_second_y_shift (n : ℕ) (k : K)
    (a b x : K) (c d y t : traceDual n k) :
    secondDifference (referenceLift n k) (a,c) (b,d) (x,y+t) =
      secondDifference (referenceLift n k) (a,c) (b,d) (x,y) +
        traceF n ((t:K)*(a*b*(a+b))) := by
  rw [reference_second_expansion,reference_second_expansion,← traceF_add (CharP.cast_eq_zero K 2)]
  apply congrArg (traceF n)
  change ((y:K)+(t:K))*(a*b*(a+b)) +
    (c:K)*((x+a+b)^3+(x+a)^3) +
    (d:K)*((x+a+b)^3+(x+b)^3) = _
  ring

-- Use the finite subtype without making a decidability assumption in the
-- mathematical statement. The instance is local to this staged file.
local instance traceDualFintype [Fintype K] (n : ℕ) (k : K) :
    Fintype (traceDual n k) := Fintype.ofFinite _

theorem reference_nonsingular_zero [Fintype K] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (a b : K) (c d : traceDual n k)
    (hs0 : a*b*(a+b)≠0) (hsk : a*b*(a+b)≠k) :
    signedCorrelation (referenceLift n k) (a,c) (b,d)=0 := by
  obtain ⟨t,ht⟩ := traceDual_separates n hn hcard k (a*b*(a+b)) hk hs0 hsk
  apply signedCorrelation_zero_of_flip _ _ _ (0,t)
  rintro ⟨x,y⟩
  change bitSign (secondDifference (referenceLift n k) (a,c) (b,d) (x+0,y+t)) = _
  rw [add_zero,reference_second_y_shift,ht]
  exact bitSign_add_one _ (secondDifference_bit _ (referenceLift_bit n hcard k) _ _ _)


-- Exact signature equality, with the same labelled directions as Paper 002.
def sameSignature {V : Type*} [AddCommGroup V] [Fintype V]
    (P Q : V → K) : Prop :=
  ∀ u v, signedCorrelation P u v=signedCorrelation Q u v

theorem signature_translation {V : Type*} [AddCommGroup V] [Fintype V]
    (P : V → K) (t : V) :
    sameSignature (fun z => P (z+t)) P := by
  classical
  intro u v
  unfold signedCorrelation
  let f : V → ℤ := fun z => bitSign (secondDifference P u v z)
  calc
    _ = ∑ z : V, f (z+t) := by
      apply Finset.sum_congr rfl
      intro z hz
      simp only [f,secondDifference]
      rw [show z+u+v+t=z+t+u+v by abel,
          show z+u+t=z+t+u by abel,show z+v+t=z+t+v by abel]
    _ = _ := Equiv.sum_comp (Equiv.addRight t) f

theorem affine_second_zero {V : Type*} [AddCommGroup V]
    (l : V →+ K) (d : K) (u v z : V) :
    secondDifference (fun x => d+l x) u v z=0 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  simp only [secondDifference,map_add]
  linear_combination (2*d+2*l z+l u+l v)*h2

theorem signature_affine_add {V : Type*} [AddCommGroup V] [Fintype V]
    (P : V → K) (l : V →+ K) (d : K) :
    sameSignature (fun x => P x+(d+l x)) P := by
  classical
  intro u v
  unfold signedCorrelation
  apply Finset.sum_congr rfl
  intro z hz
  rw [secondDifference_add,affine_second_zero,add_zero]

theorem xOffset_dependent_second_zero (h : K → K) (x a b : K)
    (hab : a*b*(a+b)=0) :
    secondDifference h a b x=0 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  rcases mul_eq_zero.mp hab with hab | hab
  · rcases mul_eq_zero.mp hab with ha | hb
    · subst a
      simp only [secondDifference,add_zero]
      linear_combination (h (x+b)+h x)*h2
    · subst b
      simp only [secondDifference,add_zero]
      linear_combination (h (x+a)+h x)*h2
  · have hb : b=a := by linear_combination hab-a*h2
    subst b
    have hx : x+a+a=x := by linear_combination a*h2
    unfold secondDifference
    rw [hx]
    linear_combination (h x+h (x+a))*h2

theorem xOffset_second_zero [Fintype K] (n : ℕ) (hcard : Fintype.card K=2^n)
    (k : K) (hk : k≠0)
    (h : K → K) (hc : classified n k h)
    (x a b : K) (hab : a*b*(a+b)=0 ∨ a*b*(a+b)=k) :
    secondDifference h a b x=0 := by
  rcases hab with he | he
  · exact xOffset_dependent_second_zero h x a b he
  · exact classified_implies_kernel n hcard k hk h hc x a b he

-- For every scalar offset classified by Paper 001, adding it to the x
-- coordinate of the actual projected lift preserves every signed correlation.
theorem signature_classified_xOffset [Fintype K] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (h : K → K) (hbit : ∀ x, bit (h x)) (hc : classified n k h) :
    sameSignature (fun z : K × traceDual n k => referenceLift n k z+h z.1)
      (referenceLift n k) := by
  classical
  rintro ⟨a,c⟩ ⟨b,d⟩
  by_cases hab : a*b*(a+b)=0 ∨ a*b*(a+b)=k
  · unfold signedCorrelation
    apply Finset.sum_congr rfl
    rintro ⟨x,y⟩ hz
    rw [secondDifference_add]
    have he :
        secondDifference (fun z : K × traceDual n k => h z.1)
          (a,c) (b,d) (x,y)=0 :=
      xOffset_second_zero n hcard k hk h hc x a b hab
    rw [he,add_zero]
  · have hs0 : a*b*(a+b)≠0 := fun he => hab (Or.inl he)
    have hsk : a*b*(a+b)≠k := fun he => hab (Or.inr he)
    rw [reference_nonsingular_zero n hn hcard k hk a b c d hs0 hsk]
    obtain ⟨t,ht⟩ := traceDual_separates n hn hcard k (a*b*(a+b)) hk hs0 hsk
    let P : K × traceDual n k → K := fun z => referenceLift n k z+h z.1
    change signedCorrelation P (a,c) (b,d)=0
    apply signedCorrelation_zero_of_flip _ _ _ (0,t)
    rintro ⟨x,y⟩
    change bitSign (secondDifference P (a,c) (b,d) (x+0,y+t)) = _
    rw [add_zero]
    have he : secondDifference P (a,c) (b,d) (x,y+t) =
        secondDifference P (a,c) (b,d) (x,y)+1 := by
      dsimp only [P]
      rw [secondDifference_add,secondDifference_add,reference_second_y_shift,ht]
      change secondDifference (referenceLift n k) (a,c) (b,d) (x,y)+1+
          secondDifference h a b x =
        secondDifference (referenceLift n k) (a,c) (b,d) (x,y)+
          secondDifference h a b x+1
      ring
    rw [he]
    apply bitSign_add_one
    apply secondDifference_bit
    intro z
    exact bit_add _ _ (referenceLift_bit n hcard k z) (hbit z.1)

-- Combine the preceding exact invariances. This is a family inclusion,
-- not the converse, parameter independence, or the cardinality theorem.
theorem signature_translated_family [Fintype K] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (h : K → K) (hbit : ∀ x, bit (h x)) (hc : classified n k h)
    (t : K × traceDual n k) (l : K × traceDual n k →+ K) (d : K) :
    sameSignature
      (fun z => (referenceLift n k (z+t)+h (z+t).1)+(d+l z))
      (referenceLift n k) := by
  intro u v
  calc
    _ = signedCorrelation (fun z => referenceLift n k (z+t)+h (z+t).1) u v :=
      signature_affine_add _ l d u v
    _ = signedCorrelation (fun z : K × traceDual n k => referenceLift n k z+h z.1) u v :=
      signature_translation (fun z : K × traceDual n k => referenceLift n k z+h z.1) t u v
    _ = _ := signature_classified_xOffset n hn hcard k hk h hbit hc u v

-- Section 2: exact reference values on mixed directions.
def cubeB (a b : K) : K := a*b*(a+b)

def mixedLinear (n : ℕ) (a b c d x : K) : K :=
  traceF n (c*cubeB b x+d*cubeB a x)

def mixedConstant (n : ℕ) (a b c d : K) : K :=
  traceF n (c*b^3+d*a^3)

theorem cubeB_add_right (a x t : K) :
    cubeB a (x+t)=cubeB a x+cubeB a t := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  unfold cubeB
  linear_combination (a*x*t)*h2

theorem mixedLinear_add (n : ℕ) (a b c d x t : K) :
    mixedLinear n a b c d (x+t)=
      mixedLinear n a b c d x+mixedLinear n a b c d t := by
  unfold mixedLinear
  rw [cubeB_add_right,cubeB_add_right,← traceF_add (CharP.cast_eq_zero K 2)]
  congr 1
  ring

theorem cube_first_expansion (x b : K) :
    (x+b)^3+x^3=b^3+cubeB b x := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  unfold cubeB
  linear_combination (x^3+b^2*x+b*x^2)*h2

theorem reference_second_reduced (n : ℕ) (k a b x : K)
    (y c d : traceDual n k)
    (hab : cubeB a b=0 ∨ cubeB a b=k) :
    secondDifference (referenceLift n k) (a,c) (b,d) (x,y) =
      mixedConstant n a b (c:K) (d:K)+mixedLinear n a b (c:K) (d:K) x := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hz (t : traceDual n k) : traceF n ((t:K)*cubeB a b)=0 := by
    rcases hab with he | he
    · simp [he,traceF]
    · rw [he]
      exact t.property
  have he : (x+a+b)^3+(x+a)^3=cubeB a b+((x+b)^3+x^3) := by
    unfold cubeB
    linear_combination cube_polar h2 x a b-((x+b)^3+x^3)*h2
  have hf : (x+a+b)^3+(x+b)^3=cubeB a b+((x+a)^3+x^3) := by
    unfold cubeB
    linear_combination cube_polar h2 x a b-((x+a)^3+x^3)*h2
  rw [reference_second_expansion,he,hf,cube_first_expansion,cube_first_expansion]
  change traceF n ((y:K)*cubeB a b+
      (c:K)*(cubeB a b+(b^3+cubeB b x))+
      (d:K)*(cubeB a b+(a^3+cubeB a x))) = _
  simp only [mul_add,traceF_add h2,hz,zero_add]
  unfold mixedConstant mixedLinear
  simp only [traceF_add h2]
  ring

-- Put the classical decision procedure in the definition, not in a
-- theorem statement whose instances must elaborate before its proof.
def referenceExpected [Fintype K] (n : ℕ) (k a b : K)
    (c d : traceDual n k) : ℤ := by
  classical
  exact if (cubeB a b=0 ∨ cubeB a b=k) ∧
    (∀ x : K, mixedLinear n a b (c:K) (d:K) x=0)
    then (Fintype.card (K × traceDual n k) : ℤ) *
      bitSign (mixedConstant n a b (c:K) (d:K))
    else 0

-- The complete formula, including the sign, for every labelled pair.
theorem reference_correlation_formula [Fintype K] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (a b : K) (c d : traceDual n k) :
    signedCorrelation (referenceLift n k) (a,c) (b,d) =
      referenceExpected n k a b c d := by
  classical
  unfold referenceExpected
  by_cases hab : cubeB a b=0 ∨ cubeB a b=k
  · by_cases hm : ∀ x : K, mixedLinear n a b (c:K) (d:K) x=0
    · have hs : (cubeB a b=0 ∨ cubeB a b=k) ∧
          (∀ x : K, mixedLinear n a b (c:K) (d:K) x=0) := ⟨hab,hm⟩
      rw [if_pos hs]
      unfold signedCorrelation
      calc
        _ = ∑ _z : K × traceDual n k, bitSign (mixedConstant n a b (c:K) (d:K)) := by
          apply Finset.sum_congr rfl
          rintro ⟨x,y⟩ hz
          rw [reference_second_reduced n k a b x y c d hab,hm x,add_zero]
        _ = _ := by simp
    · have hs : ¬ ((cubeB a b=0 ∨ cubeB a b=k) ∧
          (∀ x : K, mixedLinear n a b (c:K) (d:K) x=0)) := fun h => hm h.2
      rw [if_neg hs]
      push_neg at hm
      obtain ⟨t,ht⟩ := hm
      have hp : ∀ x : K, x^(2^n)=x := by
        intro x
        rw [← hcard]
        exact FiniteField.pow_card x
      have ht1 : mixedLinear n a b (c:K) (d:K) t=1 := by
        unfold mixedLinear at ht ⊢
        rcases traceF_bit (CharP.cast_eq_zero K 2) n hp
            ((c:K)*cubeB b t+(d:K)*cubeB a t) with he | he
        · exact False.elim (ht he)
        · exact he
      apply signedCorrelation_zero_of_flip _ _ _ (t,0)
      rintro ⟨x,y⟩
      change bitSign (secondDifference (referenceLift n k) (a,c) (b,d) (x+t,y+0)) = _
      rw [add_zero,reference_second_reduced n k a b (x+t) y c d hab,
        mixedLinear_add,ht1,← add_assoc,
        ← reference_second_reduced n k a b x y c d hab]
      exact bitSign_add_one _ (secondDifference_bit _ (referenceLift_bit n hcard k) _ _ _)
  · have hs : ¬ ((cubeB a b=0 ∨ cubeB a b=k) ∧
        (∀ x : K, mixedLinear n a b (c:K) (d:K) x=0)) := fun h => hab h.1
    rw [if_neg hs]
    exact reference_nonsingular_zero n hn hcard k hk a b c d
      (fun he => hab (Or.inl he)) (fun he => hab (Or.inr he))

-- A trace-one witness splits K into two translates of the dual hyperplane.
theorem traceDual_card_double [Fintype K] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    Fintype.card K=Fintype.card (traceDual n k)*2 := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hp : ∀ x : K, x^(2^n)=x := by
    intro x
    rw [← hcard]
    exact FiniteField.pow_card x
  obtain ⟨w,hw⟩ := trace_pairing_nonzero n hn hcard k hk
  have hadd (x : K) : traceF n ((x+w)*k)=traceF n (x*k)+1 := by
    rw [add_mul,traceF_add h2,hw]
  have hww (x : K) : x+w+w=x := by linear_combination w*h2
  have h11 : (1:K)+1=0 := by linear_combination h2
  have hmem (x : K) (hx : traceF n (x*k)≠0) :
      traceF n ((x+w)*k)=0 := by
    rcases traceF_bit h2 n hp (x*k) with he | he
    · exact False.elim (hx he)
    · rw [hadd,he,h11]
  let e : K ≃ (traceDual n k × Bool) :=
    { toFun := fun x => if hx : traceF n (x*k)=0 then (⟨x,hx⟩,false)
        else (⟨x+w,hmem x hx⟩,true)
      invFun := fun p => if p.2 then (p.1:K)+w else (p.1:K)
      left_inv := by
        intro x
        by_cases hx : traceF n (x*k)=0
        · simp [hx]
        · simp [hx,hww]
      right_inv := by
        rintro ⟨y,b⟩
        have hy : traceF n ((y:K)*k)=0 := y.property
        cases b
        · simp [hy]
        · have htw : traceF n (((y:K)+w)*k)=1 := by rw [hadd,hy,zero_add]
          simp [htw,hww] }
  simpa using Fintype.card_congr e

theorem traceDual_card [Fintype K] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    Fintype.card (traceDual n k)=2^(n-1) := by
  have he := traceDual_card_double n hn hcard k hk
  have hpw : (2:ℕ)^n = 2^(n-1)*2 := by
    calc
      2^n = 2^((n-1)+1) := congrArg (fun j : ℕ => (2:ℕ)^j) (by omega)
      _ = _ := pow_succ _ _
  rw [hcard,hpw] at he
  omega

-- The observation domain has exactly the manuscript's 2^(2n-1) points.
theorem observationDomain_card [Fintype K] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    Fintype.card (K × traceDual n k)=2^(2*n-1) := by
  rw [Fintype.card_prod,hcard,traceDual_card n hn hcard k hk,← pow_add]
  congr 1
  omega

-- Every binary-valued additive functional on K is a trace character.
-- Reuse the already audited bilinear trace representation from Paper 001.
theorem trace_character_exists [Fintype K] (n : ℕ)
    (hn : 7 ≤ n) (hcard : Fintype.card K=2^n)
    (l : K →+ K) (hl : ∀ x, bit (l x)) :
    ∃ u : K, ∀ x, l x=traceF n (x*u) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hp : ∀ x : K, x^(2^n)=x := by
    intro x
    rw [← hcard]
    exact FiniteField.pow_card x
  obtain ⟨w,hw⟩ := traceF_has_one h2 n (by omega) hcard hp
  let B (x y : K) := traceF n x*l y
  have hbit (x y : K) : bit (B x y) := by
    dsimp [B]
    rcases traceF_bit h2 n hp x with hx | hx
    · rw [hx,zero_mul]
      exact Or.inl rfl
    · rw [hx,one_mul]
      exact hl y
  have hL (x z y : K) : B (x+z) y=B x y+B z y := by
    simp only [B,traceF_add h2,add_mul]
  have hR (x y z : K) : B x (y+z)=B x y+B x z := by
    simp only [B,map_add,mul_add]
  obtain ⟨a,ha⟩ :=
    CoefficientBridge.quadratic_bilinear_trace_representation n hn hcard B hbit hL hR
  refine ⟨∑ i : Fin n, a i*w^(2^i.val),fun x => ?_⟩
  have he := ha w x
  dsimp [B] at he
  simpa only [hw,one_mul] using he

theorem trace_character_unique [Fintype K] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n)
    (u v : K) (he : ∀ x, traceF n (x*u)=traceF n (x*v)) :
    u=v := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  by_contra hne
  have huv : u+v≠0 := by
    intro h
    apply hne
    linear_combination h-v*h2
  obtain ⟨x,hx⟩ := trace_pairing_nonzero n hn hcard (u+v) huv
  rw [mul_add,traceF_add h2,he x] at hx
  have hz : traceF n (x*v)+traceF n (x*v)=0 := by
    linear_combination traceF n (x*v)*h2
  rw [hz] at hx
  exact zero_ne_one hx

-- The universal-property version of quotient-dual identification:
-- characters on K that kill k (hence factor through K/<k>) are
-- represented by precisely one member of traceDual.
theorem quotient_character_representation [Fintype K] (n : ℕ)
    (hn : 7 ≤ n) (hcard : Fintype.card K=2^n) (k : K)
    (l : K →+ K) (hl : ∀ x, bit (l x)) (hk : l k=0) :
    ∃! y : traceDual n k, ∀ x : K, l x=traceF n (x*(y:K)) := by
  obtain ⟨u,hu⟩ := trace_character_exists n hn hcard l hl
  have hum : traceF n (u*k)=0 := by
    rw [mul_comm,← hu k,hk]
  refine ⟨⟨u,hum⟩,hu,?_⟩
  intro v hv
  apply Subtype.ext
  apply trace_character_unique n (by omega) hcard
  intro x
  exact (hv x).symm.trans (hu x)

-- Cross terms from the manuscript are exactly the non-affine part of
-- translating the reference in the x coordinate.
def crossOffset (n : ℕ) (k t : K) (z : K × traceDual n k) : K :=
  traceF n ((z.2:K)*cubeB z.1 t)

def translationLinear (n : ℕ) (k t : K) : (K × traceDual n k) →+ K :=
  { toFun := fun z => traceF n ((z.2:K)*t^3)
    map_zero' := by simp [traceF]
    map_add' := by
      intro z w
      change traceF n (((z.2:K)+(w.2:K))*t^3)=_
      change traceF n (((z.2:K)+(w.2:K))*t^3)=
        traceF n ((z.2:K)*t^3)+traceF n ((w.2:K)*t^3)
      rw [add_mul,traceF_add (CharP.cast_eq_zero K 2)] }

theorem reference_translate_x (n : ℕ) (k t : K) (z : K × traceDual n k) :
    referenceLift n k (z+(t,0)) =
      referenceLift n k z+crossOffset n k t z+translationLinear n k t z := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have he : (z.1+t)^3=z.1^3+cubeB z.1 t+t^3 := by
    unfold cubeB
    linear_combination (z.1^2*t+z.1*t^2)*h2
  change traceF n (((z.2:K)+0)*(z.1+t)^3)=_
  rw [add_zero,he]
  change traceF n ((z.2:K)*(z.1^3+cubeB z.1 t+t^3)) =
    traceF n ((z.2:K)*z.1^3)+traceF n ((z.2:K)*cubeB z.1 t)+
      traceF n ((z.2:K)*t^3)
  simp only [mul_add,traceF_add h2]

theorem classified_translate [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (h : K → K) (hbit : ∀ x, bit (h x)) (hc : classified n k h) (t : K) :
    classified n k (fun x => h (x+t)) := by
  apply (CoefficientBridge.paper001_classification n hn hcard k hk
    (fun x => h (x+t)) (fun x => hbit (x+t))).mp
  have hker := classified_implies_kernel n hcard k hk h hc
  intro x a b hab
  change h (x+a+b+t)+h (x+a+t)+h (x+b+t)+h (x+t)=0
  rw [show x+a+b+t=x+t+a+b by ring,
      show x+a+t=x+t+a by ring,show x+b+t=x+t+b by ring]
  exact hker (x+t) a b hab

-- Explicit generator form in section 2: reference, classified x-only
-- offset, cross term, and arbitrary affine addition.
theorem signature_explicit_family [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (h : K → K) (hbit : ∀ x, bit (h x)) (hc : classified n k h)
    (t : K) (l : K × traceDual n k →+ K) (d : K) :
    sameSignature
      (fun z => referenceLift n k z+h z.1+crossOffset n k t z+(d+l z))
      (referenceLift n k) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hs := signature_translated_family n (by omega) hcard k hk
    (fun x => h (x+t)) (fun x => hbit (x+t))
    (classified_translate n hn hcard k hk h hbit hc t)
    (t,0) (l+translationLinear n k t) d
  have he :
      (fun z : K × traceDual n k =>
        (referenceLift n k (z+(t,0))+h ((z+(t,0)).1+t))+
          (d+(l+translationLinear n k t) z)) =
      (fun z => referenceLift n k z+h z.1+crossOffset n k t z+(d+l z)) := by
    funext z
    have ht : z.1+t+t=z.1 := by linear_combination t*h2
    change referenceLift n k (z+(t,0))+h (z.1+t+t)+
      (d+(l z+translationLinear n k t z))=_
    rw [reference_translate_x,ht]
    linear_combination translationLinear n k t z*h2
  rw [← he]
  exact hs


-- Milestone 2, manuscript Section 3, equation (1).
def artinSchreier (k v : K) : K := v^2+k*v

theorem artinSchreier_kernel (k v : K) :
    artinSchreier k v=0 ↔ v=0 ∨ v=k := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have he : artinSchreier k v=v*(v+k) := by unfold artinSchreier; ring
  rw [he,mul_eq_zero]
  constructor
  · rintro (hv | hv)
    · exact Or.inl hv
    · right
      linear_combination hv-k*h2
  · rintro (hv | hv)
    · exact Or.inl hv
    · right
      rw [hv]
      linear_combination k*h2

theorem joint_polar_identity (a b t : K) :
    b*cubeB a t+a*cubeB b t=cubeB a b*t := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  unfold cubeB
  linear_combination (a*b*t^2)*h2

theorem joint_discrepancy (a b k v w t : K)
    (hab : cubeB a b=k) (ht : k*t=b*v+a*w) :
    k^2*(cubeB a t+v)=
      a*(b^2*artinSchreier k v+a^2*artinSchreier k w) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  calc
    _ = a*(k*t)^2+a^2*k*(k*t)+k^2*v := by unfold cubeB; ring
    _ = _ := by
      rw [ht]
      unfold artinSchreier
      unfold cubeB at hab
      linear_combination -k*v*hab+(a^2*b*v*w+a^2*b*k*v)*h2

-- Exact simultaneous representatives, stronger than the quotient condition.
theorem joint_representatives_iff (a b k v w : K)
    (hk : k≠0) (hab : cubeB a b=k) :
    (∃ t : K, cubeB a t=v ∧ cubeB b t=w) ↔
      b^2*artinSchreier k v+a^2*artinSchreier k w=0 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have ha : a≠0 := by
    intro he
    apply hk
    rw [← hab,he]
    simp [cubeB]
  constructor
  · rintro ⟨t,hv,hw⟩
    have ht := joint_polar_identity a b t
    rw [hab,hv,hw] at ht
    have he := joint_discrepancy a b k v w t hab ht.symm
    rw [hv] at he
    have hvv : v+v=0 := by linear_combination v*h2
    rw [hvv,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left ha
  · intro he
    let t : K := (b*v+a*w)/k
    have ht : k*t=b*v+a*w := by
      dsimp [t]
      rw [mul_comm,div_mul_cancel₀ _ hk]
    have hd := joint_discrepancy a b k v w t hab ht
    rw [he,mul_zero] at hd
    have hz := (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ hk)
    have hv : cubeB a t=v := by linear_combination hz-v*h2
    have hp := joint_polar_identity a b t
    rw [hab,hv,ht] at hp
    have hw : cubeB b t=w := by
      have hmul : a*(cubeB b t-w)=0 := by linear_combination hp
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha)
    exact ⟨t,hv,hw⟩

-- The quotient representatives are encoded by the Artin–Schreier map.
theorem joint_quotient_image_iff (a b k v w : K)
    (hk : k≠0) (hab : cubeB a b=k) :
    (∃ t : K, artinSchreier k (cubeB a t)=artinSchreier k v ∧
      artinSchreier k (cubeB b t)=artinSchreier k w) ↔
      b^2*artinSchreier k v+a^2*artinSchreier k w=0 := by
  constructor
  · rintro ⟨t,hv,hw⟩
    rw [← hv,← hw]
    exact (joint_representatives_iff a b k _ _ hk hab).mp ⟨t,rfl,rfl⟩
  · intro he
    obtain ⟨t,hv,hw⟩ := (joint_representatives_iff a b k v w hk hab).mpr he
    exact ⟨t,congrArg (artinSchreier k) hv,congrArg (artinSchreier k) hw⟩

-- Scalar Hypothesis Q follows from the audited Paper 001 coefficient
-- classification, without assuming the conclusion as an extra axiom.
def gapPotential (n : ℕ) (c : ℕ → K) (x : K) : K :=
  ∑ i ∈ Finset.Icc 1 (n/2), traceF n (c i*x^(2^i+1))

theorem gapPotential_polar (n : ℕ) (c : ℕ → K) (a b : K) :
    gapPotential n c (a+b)+gapPotential n c a+gapPotential n c b =
      ∑ i ∈ Finset.Icc 1 (n/2),
        traceF n (c i*(a^(2^i)*b+a*b^(2^i))) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  unfold gapPotential
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← traceF_add h2,← traceF_add h2]
  congr 1
  simp only [pow_succ,pow_two_pow_add h2]
  linear_combination (c i*(a^(2^i)*a+b^(2^i)*b))*h2

theorem hypothesisQ_scalar [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (B : K → K → K) (hbit : ∀ a b, bit (B a b))
    (hL : ∀ a t b, B (a+t) b=B a b+B t b)
    (hR : ∀ a b t, B a (b+t)=B a b+B a t)
    (hsym : ∀ a b, B a b=B b a)
    (halt : ∀ a, B a a=0)
    (hvan : ∀ a b, cubeB a b=k → B a b=0) :
    ∃ c e : K, traceF n (c*k)=0 ∧ bit e ∧
      ∀ a b, B a b=traceF n (c*cubeB a b)+
        e*traceF n ((k⁻¹)^3*(a^8*b+a*b^8)) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  obtain ⟨c,hc⟩ := CoefficientBridge.quadratic_polar_reconstruction
    n hn hcard B hbit hL hR hsym halt
  have hv (a b : K) (hab : a*b*(a+b)=k) :
      (∑ i ∈ Finset.Icc 1 (n/2),
        traceF n (c i*(a^(2^i)*b+a*b^(2^i))))=0 := by
    rw [← hc]
    exact hvan a b hab
  obtain ⟨e,he,hck,hform⟩ :=
    CoefficientBridge.low_gap_classification_from_polar n hn hcard c k hk hv
  refine ⟨c 1,e,hck,he,fun a b => ?_⟩
  rw [hc,← gapPotential_polar]
  have hf (x : K) : gapPotential n c x =
      traceF n (c 1*x^3)+e*traceF n ((k⁻¹)^3*x^9) := hform x
  rw [hf,hf,hf]
  have h3 : traceF n (c 1*(a+b)^3)+traceF n (c 1*a^3)+
      traceF n (c 1*b^3)=traceF n (c 1*cubeB a b) := by
    rw [← traceF_add h2,← traceF_add h2]
    apply congrArg (traceF n)
    unfold cubeB
    have hh := cube_polar h2 0 a b
    simp at hh
    linear_combination c 1*hh
  have h9 : traceF n ((k⁻¹)^3*(a+b)^9)+traceF n ((k⁻¹)^3*a^9)+
      traceF n ((k⁻¹)^3*b^9)=traceF n ((k⁻¹)^3*(a^8*b+a*b^8)) := by
    rw [← traceF_add h2,← traceF_add h2]
    apply congrArg (traceF n)
    have hh := ninth_polar h2 0 a b
    simp at hh
    linear_combination (k⁻¹)^3*hh
  linear_combination h3+e*h9

theorem artinSchreier_add (k v w : K) :
    artinSchreier k (v+w)=artinSchreier k v+artinSchreier k w := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  unfold artinSchreier
  linear_combination v*w*h2

theorem artinSchreier_trace_zero [Fintype K] (n : ℕ) (hn : 0<n)
    (hcard : Fintype.card K=2^n) (k v : K) (hk : k≠0) :
    traceF n (artinSchreier k v/k^2)=0 := by
  apply (artin_schreier_trace_iff n hn hcard _).mpr
  refine ⟨v/k,?_⟩
  unfold artinSchreier
  field_simp
  <;> ring

-- The actual joint-image equation produces an alternating scalar polar
-- for each trace character. This is the input to Hypothesis Q.
def jointScalarPolar (n : ℕ) (k u : K) (g : K →+ K) (a b : K) : K :=
  traceF n (u*(b^2*artinSchreier k (g a)+a^2*artinSchreier k (g b)))

theorem jointScalar_hypothesisQ [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k u : K) (hk : k≠0)
    (g : K →+ K)
    (hj : ∀ a b, cubeB a b=k →
      ∃ t, artinSchreier k (cubeB a t)=artinSchreier k (g a) ∧
        artinSchreier k (cubeB b t)=artinSchreier k (g b)) :
    ∃ c e : K, traceF n (c*k)=0 ∧ bit e ∧
      ∀ a b, jointScalarPolar n k u g a b=
        traceF n (c*cubeB a b)+
        e*traceF n ((k⁻¹)^3*(a^8*b+a*b^8)) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hp (x : K) : x^(2^n)=x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  apply hypothesisQ_scalar n hn hcard k hk (jointScalarPolar n k u g)
  · intro a b
    exact traceF_bit h2 n hp _
  · intro a t b
    unfold jointScalarPolar
    rw [map_add,artinSchreier_add,square_add_char_two h2,← traceF_add h2]
    apply congrArg (traceF n)
    ring
  · intro a b t
    unfold jointScalarPolar
    rw [map_add,artinSchreier_add,square_add_char_two h2,← traceF_add h2]
    apply congrArg (traceF n)
    ring
  · intro a b
    unfold jointScalarPolar
    apply congrArg (traceF n)
    ring
  · intro a
    unfold jointScalarPolar
    have hz : a^2*artinSchreier k (g a)+a^2*artinSchreier k (g a)=0 := by
      linear_combination (a^2*artinSchreier k (g a))*h2
    simp [hz,traceF]
  · intro a b hab
    have hz := (joint_quotient_image_iff a b k (g a) (g b) hk hab).mp (hj a b hab)
    simp [jointScalarPolar,hz,traceF]

-- The quotient encoding is faithful and the translation parameter is unique.
theorem artinSchreier_eq_iff (k v w : K) :
    artinSchreier k v=artinSchreier k w ↔ v+w=0 ∨ v+w=k := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  rw [← artinSchreier_kernel,artinSchreier_add]
  constructor <;> intro he
  · rw [he]
    linear_combination artinSchreier k w*h2
  · linear_combination he-artinSchreier k w*h2

theorem translation_parameter_injective [Fintype K] (n : ℕ)
    (hn : 7 ≤ n) (hcard : Fintype.card K=2^n) (k : K)
    (t s : K)
    (he : ∀ a, artinSchreier k (cubeB a t)=artinSchreier k (cubeB a s)) :
    t=s := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  by_contra hne
  have hts : t+s≠0 := by
    intro hz
    apply hne
    linear_combination hz-s*h2
  let u := t+s
  have hu (a : K) : cubeB a u=0 ∨ cubeB a u=k := by
    dsimp [u]
    rw [cubeB_add_right]
    exact (artinSchreier_eq_iff k _ _).mp (he a)
  have hpoly (a : K) : artinSchreier k (cubeB a u)=0 :=
    (artinSchreier_kernel k _).mpr (hu a)
  -- Reuse Paper 001's audited coefficient isolation instead of
  -- relying on polynomial simplifier normal forms.
  classical
  let S : Finset ℕ := {1,2,4}
  let W : ℕ → K := fun i =>
    if i=4 then u^2 else if i=2 then u^4+k*u else k*u^2
  have hv (a : K) (_ : a≠0) : (∑ i ∈ S, W i*a^i)=0 := by
    have hz := hpoly a
    unfold artinSchreier cubeB at hz
    simp [S,W]
    linear_combination hz-(a^3*u^3)*h2
  have hb (i : ℕ) (hi : i ∈ S) : i≤4 := by
    simp [S] at hi
    omega
  have hB : 4 < Fintype.card K-1 := by
    rw [hcard]
    have hp : 2^7 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) hn
    omega
  have hiso (i : ℕ) : i ∈ S ∧ i=4 ↔ i=4 := by
    constructor
    · exact fun h => h.2
    · intro hi
      subst i
      simp [S]
  have hz := CoefficientBridge.isolated_fiber_single_zero S
    (fun i : ℕ => i) W 4 4 4 hb hB hv hiso
  have hz' : u^2=0 := by simpa [W] using hz
  exact (pow_ne_zero 2 hts) hz'

-- The manuscript's explicit coefficient expansion of H_0(B(a,t)).
theorem artinSchreier_cubeB_expansion (k a t : K) :
    artinSchreier k (cubeB a t)=
      k*t^2*a+(t^4+k*t)*a^2+t^2*a^4 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  unfold artinSchreier cubeB
  linear_combination (a^3*t^3)*h2

-- Once coefficient support has been reduced to indices 0,1,2, the trace
-- condition alone forces the remaining coefficient and hence the translation.
theorem reduced_coefficients_translation [Fintype K] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (g : K → K) (z1 z2 t : K) (ht : t^2=z2)
    (he : ∀ a, artinSchreier k (g a)=k*z2*a+z1*a^2+z2*a^4) :
    ∀ a, artinSchreier k (g a)=artinSchreier k (cubeB a t) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hp : ∀ x : K, x^(2^n)=x := by
    intro x
    rw [← hcard]
    exact FiniteField.pow_card x
  let d := z1+(t^4+k*t)
  have hd (a : K) :
      artinSchreier k (g a)+artinSchreier k (cubeB a t)=d*a^2 := by
    rw [he,artinSchreier_cubeB_expansion,ht]
    dsimp [d]
    linear_combination (k*z2*a+z2*a^4)*h2
  have hz (a : K) : traceF n (d*a^2/k^2)=0 := by
    rw [← hd,add_div,traceF_add h2,
      artinSchreier_trace_zero n hn hcard k _ hk,
      artinSchreier_trace_zero n hn hcard k _ hk,add_zero]
  have hsq : Function.Surjective (fun a : K => a^2) := by
    apply Finite.surjective_of_injective
    intro a b hab
    change a^2=b^2 at hab
    have hh : (a+b)^2=0 := by
      rw [square_add_char_two h2,hab]
      linear_combination b^2*h2
    have hh' : a+b=0 := by
      by_contra hne
      exact (pow_ne_zero 2 hne) hh
    linear_combination hh'-b*h2
  have hd0 : d=0 := by
    by_contra hne
    obtain ⟨y,hy⟩ := trace_pairing_nonzero n hn hcard (d/k^2)
      (div_ne_zero hne (pow_ne_zero _ hk))
    obtain ⟨a,ha⟩ := hsq y
    change a^2=y at ha
    have hh := hz a
    rw [ha,show d*y/k^2=y*(d/k^2) by ring,hy] at hh
    exact one_ne_zero hh
  intro a
  have hh := hd a
  rw [hd0,zero_mul] at hh
  linear_combination hh-artinSchreier k (cubeB a t)*h2

-- Bivariate coefficient uniqueness is a specialization of the audited
-- three-variable extraction theorem, with the third index supported at 0.
theorem bivariate_frobenius_unique [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (A : Fin n → Fin n → K)
    (hA : ∀ x y : K, (∑ i : Fin n, ∑ j : Fin n,
      A i j*x^(2^i.val)*y^(2^j.val))=0) :
    ∀ i j, A i j=0 := by
  classical
  let o : Fin n := ⟨0,by omega⟩
  let T (i j l : Fin n) : K := if l=o then A i j else 0
  have hz (x y z : K) :
      (∑ i : Fin n,∑ j : Fin n,∑ l : Fin n,
        T i j l*x^(2^i.val)*y^(2^j.val)*z^(2^l.val))=0 := by
    calc
      _ = (∑ i : Fin n,∑ j : Fin n,A i j*x^(2^i.val)*y^(2^j.val))*z := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_eq_single o]
        · simp [T,o]
        · intro l hl hne
          simp [T,hne]
        · simp
      _ = 0 := by rw [hA,zero_mul]
  intro i j
  have hh := CoefficientBridge.cubic_frobenius_coefficients_zero n hn hcard T hz i j o
  simpa [T] using hh

-- A trace-coordinate reconstruction works with any finite family of
-- trace characters that reconstructs the identity; basis construction
-- is kept separate from the algebraic recombination.
theorem joint_vector_recombine [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (g : K →+ K)
    (hj : ∀ a b, cubeB a b=k →
      ∃ t, artinSchreier k (cubeB a t)=artinSchreier k (g a) ∧
        artinSchreier k (cubeB b t)=artinSchreier k (g b))
    (I : Type*) [Fintype I] (r u : I → K)
    (hr : ∀ x : K, x=∑ i : I,r i*traceF n (u i*x)) :
    ∃ (M : K →+ K) (v : K), M k=0 ∧
      ∀ a b, b^2*artinSchreier k (g a)+a^2*artinSchreier k (g b)=
        M (cubeB a b)+v*traceF n ((k⁻¹)^3*(a^8*b+a*b^8)) := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hex (i : I) := jointScalar_hypothesisQ n hn hcard k (u i) hk g hj
  choose c e hc he hform using hex
  let M : K →+ K :=
    { toFun := fun s => ∑ i : I,r i*traceF n (c i*s)
      map_zero' := by simp [traceF]
      map_add' := by
        intro x y
        simp only [mul_add,traceF_add h2,Finset.sum_add_distrib] }
  refine ⟨M,∑ i : I,r i*e i,?_,?_⟩
  · change (∑ i : I,r i*traceF n (c i*k))=0
    simp [hc]
  · intro a b
    calc
      _ = ∑ i : I,r i*jointScalarPolar n k (u i) g a b := hr _
      _ = _ := by
        simp only [hform,mul_add,Finset.sum_add_distrib,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring

-- Coefficient comparison on the two independent Frobenius variables.
def jointLeftCoeff {n : ℕ} (o : Fin n) (z : Fin n → K)
    (i j : Fin n) : K :=
  (if j=o then z i else 0)+(if i=o then z j else 0)

theorem jointLeftCoeff_expansion (n : ℕ) (hn : 7 ≤ n)
    (z : Fin n → K) (a b : K) :
    b^2*(∑ i : Fin n,z i*a^(2^i.val))+
      a^2*(∑ i : Fin n,z i*b^(2^i.val))=
      ∑ i : Fin n,∑ j : Fin n,
        jointLeftCoeff ⟨1,by omega⟩ z i j*a^(2^i.val)*b^(2^j.val) := by
  classical
  let o : Fin n := ⟨1,by omega⟩
  let F (i j : Fin n) : K := (if j=o then z i else 0)*a^(2^i.val)*b^(2^j.val)
  let G (i j : Fin n) : K := (if i=o then z j else 0)*a^(2^i.val)*b^(2^j.val)
  have hf : (∑ i : Fin n,∑ j : Fin n,F i j)=
      b^2*(∑ i : Fin n,z i*a^(2^i.val)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single o]
    · simp [F,o]
      ring
    · intro j hj hne
      simp [F,hne]
    · simp
  have hg : (∑ i : Fin n,∑ j : Fin n,G i j)=
      a^2*(∑ i : Fin n,z i*b^(2^i.val)) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_eq_single o]
    · simp [G,o]
      ring
    · intro i hi hne
      simp [G,hne]
    · simp
  rw [← hf,← hg,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  change (if j=o then z i else 0)*a^(2^i.val)*b^(2^j.val)+
    (if i=o then z j else 0)*a^(2^i.val)*b^(2^j.val)=
    ((if j=o then z i else 0)+(if i=o then z j else 0))*a^(2^i.val)*b^(2^j.val)
  ring

-- A common coefficient array for both gap-one and gap-three terms.
def jointShift (n : ℕ) (hn : 0<n) (s : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.val+s)%n,Nat.mod_lt _ hn⟩

def jointCyclicCoeff (n : ℕ) (hn : 0<n) (s : ℕ)
    (w : Fin n → K) (i j : Fin n) : K :=
  (if j=jointShift n hn s i then w i else 0)+
    (if i=jointShift n hn s j then w j else 0)

theorem jointCyclicCoeff_expansion [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (s : ℕ) (hs : s<n)
    (w : Fin n → K) (a b : K) :
    (∑ i : Fin n,w i*(a*b^(2^s)+a^(2^s)*b)^(2^i.val)) =
    ∑ i : Fin n,∑ j : Fin n,
      jointCyclicCoeff n (by omega) s w i j*a^(2^i.val)*b^(2^j.val) := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hperiod (x : K) : x^(2^n)=x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  let J := jointShift n (by omega) s
  have hJ (i : Fin n) :
      (i.val+s<n ∧ (J i).val=i.val+s) ∨
      (n ≤ i.val+s ∧ (J i).val=i.val+s-n) :=
    CoefficientBridge.sum_index_mod_cases n i.val s i.isLt hs
  have hpow (i : Fin n) (x : K) :
      x^(2^(i.val+s))=x^(2^(J i).val) := by
    rcases hJ i with ⟨_,he⟩ | ⟨hle,he⟩
    · rw [he]
    · rw [he]
      conv_lhs => rw [show i.val+s=n+(i.val+s-n) by omega,pow_add,pow_mul,hperiod]
  let W (i j : Fin n) : K := if j=J i then w i else 0
  have hf (x y : K) :
      (∑ i : Fin n,w i*(x*y^(2^s))^(2^i.val)) =
        ∑ i : Fin n,∑ j : Fin n,W i j*x^(2^i.val)*y^(2^j.val) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single (J i)]
    · simp only [W,if_pos rfl,mul_pow,← pow_mul,← pow_add]
      rw [show s+i.val=i.val+s by omega,hpow i y]
      ring
    · intro j hj hne
      simp [W,hne]
    · simp
  simp only [pow_two_pow_add h2,mul_add,Finset.sum_add_distrib]
  have ht : (∑ i : Fin n,w i*(a^(2^s)*b)^(2^i.val)) =
      ∑ i : Fin n,w i*(b*a^(2^s))^(2^i.val) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comm (a^(2^s)) b]
  rw [ht,hf a b,hf b a]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  change W i j*a^(2^i.val)*b^(2^j.val)+W j i*b^(2^j.val)*a^(2^i.val)=
    (W i j+W j i)*a^(2^i.val)*b^(2^j.val)
  ring

-- Connecting the generic cyclic expansion to the additive map M.
theorem jointCubeCoeff_expansion [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (m : Fin n → K) (a b : K) :
    (∑ i : Fin n,m i*(cubeB a b)^(2^i.val)) =
      ∑ i : Fin n,∑ j : Fin n,
        jointCyclicCoeff n (by omega) 1 m i j*a^(2^i.val)*b^(2^j.val) := by
  have he : cubeB a b=a*b^(2^1)+a^(2^1)*b := by
    unfold cubeB
    norm_num <;> ring
  rw [he]
  exact jointCyclicCoeff_expansion n hn hcard 1 (by omega) m a b

-- Connecting the same array to the gap-three trace term.
theorem jointGapCoeff_expansion [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (u a b : K) :
    traceF n (u*(a^8*b+a*b^8))=
      ∑ i : Fin n,∑ j : Fin n,
        jointCyclicCoeff n (by omega) 3 (fun i => u^(2^i.val)) i j*
          a^(2^i.val)*b^(2^j.val) := by
  have he : a^8*b+a*b^8=a*b^(2^3)+a^(2^3)*b := by
    norm_num <;> ring
  rw [he]
  unfold traceF
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [mul_pow]
  exact jointCyclicCoeff_expansion n hn hcard 3 (by omega)
    (fun i => u^(2^i.val)) a b

-- Trace coordinates exist unconditionally; use the actual F_2 basis,
-- without needing to compute its dual basis explicitly.
theorem trace_coordinate_reconstruction [Fintype K] (n : ℕ)
    (hn : 7 ≤ n) (hcard : Fintype.card K=2^n) :
    ∃ (d : ℕ) (r u : Fin d → K),
      ∀ x : K, x=∑ i,r i*traceF n (u i*x) := by
  classical
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  let b := Module.finBasis (ZMod 2) K
  let L (i : Fin (Module.finrank (ZMod 2) K)) : K →+ K :=
    (algebraMap (ZMod 2) K).toAddMonoidHom.comp (b.coord i).toAddMonoidHom
  have hl (i : Fin (Module.finrank (ZMod 2) K)) (x : K) : bit (L i x) := by
    change bit (algebraMap (ZMod 2) K (b.coord i x))
    generalize b.coord i x = c
    fin_cases c
    · exact Or.inl (map_zero (algebraMap (ZMod 2) K))
    · exact Or.inr (map_one (algebraMap (ZMod 2) K))
  have hex (i : Fin (Module.finrank (ZMod 2) K)) :=
    trace_character_exists n hn hcard (L i) (hl i)
  choose u hu using hex
  refine ⟨Module.finrank (ZMod 2) K,fun i => b i,u,fun x => ?_⟩
  calc
    x = ∑ i,b.repr x i • b i := (b.sum_repr x).symm
    _ = ∑ i,b i*traceF n (u i*x) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_comm (u i) x,← hu i x]
      change b.repr x i • b i=b i*algebraMap (ZMod 2) K (b.coord i x)
      rw [Algebra.smul_def]
      rw [show b.coord i x=b.repr x i from rfl]
      ring

theorem joint_vector_recombine_full [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (g : K →+ K)
    (hj : ∀ a b, cubeB a b=k →
      ∃ t, artinSchreier k (cubeB a t)=artinSchreier k (g a) ∧
        artinSchreier k (cubeB b t)=artinSchreier k (g b)) :
    ∃ (M : K →+ K) (v : K), M k=0 ∧
      ∀ a b, b^2*artinSchreier k (g a)+a^2*artinSchreier k (g b)=
        M (cubeB a b)+v*traceF n ((k⁻¹)^3*(a^8*b+a*b^8)) := by
  obtain ⟨d,r,u,hr⟩ := trace_coordinate_reconstruction (K:=K) n hn hcard
  exact joint_vector_recombine n hn hcard k hk g hj _ r u hr

-- Bivariate coefficient equality of the two expanded expressions.
theorem joint_coefficient_equality [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (z m : Fin n → K) (v u : K)
    (he : ∀ a b : K,
      b^2*(∑ i : Fin n,z i*a^(2^i.val))+
        a^2*(∑ i : Fin n,z i*b^(2^i.val))=
        (∑ i : Fin n,m i*(cubeB a b)^(2^i.val))+
          v*traceF n (u*(a^8*b+a*b^8))) :
    ∀ i j, jointLeftCoeff ⟨1,by omega⟩ z i j=
      jointCyclicCoeff n (by omega) 1 m i j+
        v*jointCyclicCoeff n (by omega) 3 (fun i => u^(2^i.val)) i j := by
  classical
  let L (i j : Fin n) := jointLeftCoeff ⟨1,by omega⟩ z i j
  let R (i j : Fin n) := jointCyclicCoeff n (by omega) 1 m i j+
    v*jointCyclicCoeff n (by omega) 3 (fun i => u^(2^i.val)) i j
  have hR (a b : K) :
      (∑ i : Fin n,∑ j : Fin n,R i j*a^(2^i.val)*b^(2^j.val)) =
        (∑ i : Fin n,m i*(cubeB a b)^(2^i.val))+
          v*traceF n (u*(a^8*b+a*b^8)) := by
    rw [jointCubeCoeff_expansion n hn hcard,
      jointGapCoeff_expansion n hn hcard,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [R]
    ring
  have hz (a b : K) : (∑ i : Fin n,∑ j : Fin n,
      (L i j-R i j)*a^(2^i.val)*b^(2^j.val))=0 := by
    simp only [sub_mul,Finset.sum_sub_distrib,hR]
    change (∑ i : Fin n,∑ j : Fin n,jointLeftCoeff ⟨1,by omega⟩ z i j*
      a^(2^i.val)*b^(2^j.val))-_ = 0
    rw [← jointLeftCoeff_expansion n hn z a b]
    rw [he,sub_self]
  intro i j
  exact sub_eq_zero.mp (bivariate_frobenius_unique n hn hcard
    (fun i j => L i j-R i j) hz i j)

-- Pure cyclic-index rigidity: isolate the gap-three coefficient, then
-- force the support of both linearized maps onto the surviving indices.
theorem joint_coefficient_support (n : ℕ) (hn : 7 ≤ n)
    (z m : Fin n → K) (u v : K) (hu : u≠0)
    (he : ∀ i j, jointLeftCoeff ⟨1,by omega⟩ z i j=
      jointCyclicCoeff n (by omega) 1 m i j+
        v*jointCyclicCoeff n (by omega) 3 (fun i => u^(2^i.val)) i j) :
    let o : Fin n := ⟨0,by omega⟩
    let p : Fin n := ⟨1,by omega⟩
    let q : Fin n := ⟨2,by omega⟩
    v=0 ∧ (∀ i, i≠o → i≠p → i≠q → z i=0) ∧
      (∀ i, i≠o → i≠p → m i=0) ∧ m o=z o ∧ m p=z q := by
  classical
  let o : Fin n := ⟨0,by omega⟩
  let p : Fin n := ⟨1,by omega⟩
  let q : Fin n := ⟨2,by omega⟩
  let r : Fin n := ⟨5,by omega⟩
  let J := jointShift n (by omega)
  have hJ (s : ℕ) (i : Fin n) (hs : s<n) :
      (i.val+s<n ∧ (J s i).val=i.val+s) ∨
      (n ≤ i.val+s ∧ (J s i).val=i.val+s-n) :=
    CoefficientBridge.sum_index_mod_cases n i.val s i.isLt hs
  have ho : o.val=0 := rfl
  have hp : p.val=1 := rfl
  have hq : q.val=2 := rfl
  have hr : r.val=5 := rfl
  have hneQP : q≠p := by intro h; have := congrArg Fin.val h; omega
  have hneRP : r≠p := by intro h; have := congrArg Fin.val h; omega
  have h1 : r≠J 1 q := by
    intro h
    have := congrArg Fin.val h
    have := hJ 1 q (by omega)
    omega
  have h2 : q≠J 1 r := by
    intro h
    have := congrArg Fin.val h
    have := hJ 1 r (by omega)
    omega
  have h3 : r=J 3 q := by
    apply Fin.ext
    have := hJ 3 q (by omega)
    omega
  have h4 : q≠J 3 r := by
    intro h
    have := congrArg Fin.val h
    have := hJ 3 r (by omega)
    omega
  have hv0 : v=0 := by
    have hh := he q r
    change jointLeftCoeff p z q r=
      (if r=J 1 q then m q else 0)+(if q=J 1 r then m r else 0)+
        v*((if r=J 3 q then u^(2^q.val) else 0)+
          (if q=J 3 r then u^(2^r.val) else 0)) at hh
    simp only [jointLeftCoeff,if_neg hneQP,if_neg hneRP,if_neg h1,if_neg h2,
      if_pos h3,if_neg h4,zero_add,add_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (pow_ne_zero _ hu)
  have hE (i j : Fin n) :
      jointLeftCoeff p z i j=
        (if j=J 1 i then m i else 0)+(if i=J 1 j then m j else 0) := by
    simpa only [hv0,zero_mul,add_zero,jointCyclicCoeff] using he i j
  have hOp : J 1 o=p := by
    apply Fin.ext
    have := hJ 1 o (by omega)
    omega
  have hPq : J 1 p=q := by
    apply Fin.ext
    have := hJ 1 p (by omega)
    omega
  have hback (i : Fin n) (hi : i≠o) : p≠J 1 i := by
    intro heq
    have hval := congrArg Fin.val heq
    have hc := hJ 1 i (by omega)
    have hi' := i.isLt
    apply hi
    apply Fin.ext
    omega
  have hcycle (i : Fin n) : i≠J 1 (J 1 i) := by
    intro heq
    have hval := congrArg Fin.val heq
    have hc := hJ 1 i (by omega)
    have hd := hJ 1 (J 1 i) (by omega)
    omega
  refine ⟨hv0,?_,?_,?_,?_⟩
  · intro i hi0 hi1 hi2
    change i≠o at hi0
    change i≠p at hi1
    change i≠q at hi2
    have hh := hE i p
    simp only [jointLeftCoeff,if_pos rfl,if_neg hi1,if_neg (hback i hi0),
      hPq,if_neg hi2,zero_add,add_zero] at hh
    simpa using hh
  · intro i hi0 hi1
    change i≠o at hi0
    change i≠p at hi1
    have hh := hE i (J 1 i)
    have hjo : J 1 i≠p := Ne.symm (hback i hi0)
    have hz : (0:K)=m i := by
      simp only [jointLeftCoeff,if_neg hi1,if_neg hjo,if_pos rfl,
        if_neg (hcycle i),zero_add,add_zero] at hh
      simpa using hh
    exact hz.symm
  · have hh := hE o p
    have hop : o≠p := by intro h; have := congrArg Fin.val h; omega
    have hoq : o≠q := by intro h; have := congrArg Fin.val h; omega
    simpa [jointLeftCoeff,hop,hOp,hPq,hoq] using hh.symm
  · have hh := hE p q
    have hback' : p≠J 1 q := hback q (by intro h; have := congrArg Fin.val h; omega)
    simpa [jointLeftCoeff,hneQP,hPq,hback'] using hh.symm

-- Finish the additive lift theorem from the coefficient-support calculation.
theorem joint_translation_of_recombined [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) (g M : K →+ K)
    (v : K) (hM : M k=0)
    (he : ∀ a b, b^2*artinSchreier k (g a)+a^2*artinSchreier k (g b)=
      M (cubeB a b)+v*traceF n ((k⁻¹)^3*(a^8*b+a*b^8))) :
    ∃! t : K, ∀ a, artinSchreier k (g a)=artinSchreier k (cubeB a t) := by
  classical
  let Z : K →+ K :=
    { toFun := fun a => artinSchreier k (g a)
      map_zero' := by simp [artinSchreier]
      map_add' := by intro a b; rw [map_add,artinSchreier_add] }
  obtain ⟨z,hz⟩ := CoefficientBridge.quadratic_linearized_representation n hn hcard Z
  obtain ⟨m,hm⟩ := CoefficientBridge.quadratic_linearized_representation n hn hcard M
  have hz' (a : K) : artinSchreier k (g a)=∑ i : Fin n,z i*a^(2^i.val) := hz a
  have hE (a b : K) :
      b^2*(∑ i : Fin n,z i*a^(2^i.val))+
        a^2*(∑ i : Fin n,z i*b^(2^i.val))=
        (∑ i : Fin n,m i*(cubeB a b)^(2^i.val))+
        v*traceF n ((k⁻¹)^3*(a^8*b+a*b^8)) := by
    rw [← hz' a,← hz' b,← hm]
    exact he a b
  have hc := joint_coefficient_equality n hn hcard z m v ((k⁻¹)^3) hE
  obtain ⟨hv,hzs,hms,hm0,hm1⟩ := joint_coefficient_support n hn z m
    ((k⁻¹)^3) v (pow_ne_zero _ (inv_ne_zero hk)) hc
  let o : Fin n := ⟨0,by omega⟩
  let p : Fin n := ⟨1,by omega⟩
  let q : Fin n := ⟨2,by omega⟩
  have hop : o≠p := by intro h; have hh := congrArg Fin.val h; change 0=1 at hh; omega
  have hoq : o≠q := by intro h; have hh := congrArg Fin.val h; change 0=2 at hh; omega
  have hpq : p≠q := by intro h; have hh := congrArg Fin.val h; change 1=2 at hh; omega
  have hmf (x : K) : M x=m o*x+m p*x^2 := by
    rw [hm x]
    calc
      _ = ∑ i ∈ ({o,p}:Finset (Fin n)),m i*x^(2^i.val) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i hi hni
        have hni' : i≠o ∧ i≠p := by simpa using hni
        rw [hms i hni'.1 hni'.2,zero_mul]
      _ = _ := by simp [Finset.sum_insert,hop,o,p] <;> ring
  have hzf (x : K) : artinSchreier k (g x)=z o*x+z p*x^2+z q*x^4 := by
    rw [hz' x]
    calc
      _ = ∑ i ∈ ({o,p,q}:Finset (Fin n)),z i*x^(2^i.val) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i hi hni
        have hni' : i≠o ∧ i≠p ∧ i≠q := by simpa [not_or] using hni
        rw [hzs i hni'.1 hni'.2.1 hni'.2.2,zero_mul]
      _ = _ := by
        simp [Finset.sum_insert,hop,hoq,hpq,o,p,q] <;> ring
  have hr : z o=k*z q := by
    have h := hmf k
    rw [hM,hm0,hm1] at h
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    apply (mul_right_cancel₀ hk)
    linear_combination -h-(z q*k^2)*h2
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hsq : Function.Surjective (fun a : K => a^2) := by
    apply Finite.surjective_of_injective
    intro a b hab
    change a^2=b^2 at hab
    have hh : (a+b)^2=0 := by
      rw [square_add_char_two h2,hab]
      linear_combination b^2*h2
    have hh' : a+b=0 := by
      by_contra hne
      exact (pow_ne_zero 2 hne) hh
    linear_combination hh'-b*h2
  obtain ⟨t,ht⟩ := hsq (z q)
  have ht' (a : K) : artinSchreier k (g a)=artinSchreier k (cubeB a t) :=
    reduced_coefficients_translation n (by omega) hcard k hk g (z p) (z q) t ht
      (fun a => by rw [hzf a,hr])
      a
  refine ⟨t,ht',?_⟩
  intro s hs
  apply translation_parameter_injective n hn hcard k s t
  intro a
  exact (hs a).symm.trans (ht' a)

theorem joint_translation_additive_lift [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (g : K →+ K)
    (hj : ∀ a b, cubeB a b=k →
      ∃ t, artinSchreier k (cubeB a t)=artinSchreier k (g a) ∧
        artinSchreier k (cubeB b t)=artinSchreier k (g b)) :
    ∃! t : K, ∀ a, artinSchreier k (g a)=artinSchreier k (cubeB a t) := by
  obtain ⟨M,v,hM,he⟩ := joint_vector_recombine_full n hn hcard k hk g hj
  exact joint_translation_of_recombined n hn hcard k hk g M v hM he

-- A complementary projection onto the trace hyperplane. The pairing
-- condition is the only requirement on the chosen complement.
def traceProjection [Fintype K] (n : ℕ) (hcard : Fintype.card K=2^n)
    (k w : K) (hw : traceF n (w*k)=1) : K →+ traceDual n k := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hp (x : K) : x^(2^n)=x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have hmem (x : K) : traceF n ((x+traceF n (x*k)*w)*k)=0 := by
    rcases traceF_bit h2 n hp (x*k) with h | h
    · rw [h,zero_mul,add_zero,h]
    · rw [h,one_mul,add_mul,traceF_add h2,h,hw]
      linear_combination h2
  exact
    { toFun := fun x => ⟨x+traceF n (x*k)*w,hmem x⟩
      map_zero' := by
        apply Subtype.ext
        change (0:K)+traceF n (0*k)*w=0
        simp [traceF]
      map_add' := by
        intro x y
        apply Subtype.ext
        change x+y+traceF n ((x+y)*k)*w=
          (x+traceF n (x*k)*w)+(y+traceF n (y*k)*w)
        rw [add_mul,traceF_add h2]
        ring }

theorem traceProjection_fix [Fintype K] (n : ℕ) (hcard : Fintype.card K=2^n)
    (k w : K) (hw : traceF n (w*k)=1) (y : traceDual n k) :
    traceProjection n hcard k w hw (y:K)=y := by
  apply Subtype.ext
  change (y:K)+traceF n ((y:K)*k)*w=y
  rw [y.property,zero_mul,add_zero]

-- Every binary character of the actual trace-dual space has exactly
-- one representative in the complementary hyperplane.
theorem traceDual_character_normalized [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k w : K) (hk : k≠0)
    (hw : traceF n (w*k)=1) (l : traceDual n k →+ K)
    (hl : ∀ y, bit (l y)) :
    ∃! v : K, traceF n (v*w)=0 ∧
      ∀ y : traceDual n k, l y=traceF n ((y:K)*v) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hp (x : K) : x^(2^n)=x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  let P := traceProjection n hcard k w hw
  let L : K →+ K := l.comp P
  obtain ⟨t,ht⟩ := trace_character_exists n hn hcard L (fun x => hl (P x))
  have hw' : traceF n (k*w)=1 := by rwa [mul_comm]
  let v := t+traceF n (t*w)*k
  have hv0 : traceF n (v*w)=0 :=
    (traceProjection n hcard w k hw' t).property
  have hv (y : traceDual n k) : l y=traceF n ((y:K)*v) := by
    have he := ht (y:K)
    change l (P (y:K))=traceF n ((y:K)*t) at he
    rw [show P (y:K)=y from traceProjection_fix n hcard k w hw y] at he
    rw [he]
    dsimp [v]
    rcases traceF_bit h2 n hp (t*w) with h | h
    · rw [h,zero_mul,add_zero]
    · rw [h,one_mul,mul_add,traceF_add h2,y.property,add_zero]
  refine ⟨v,⟨hv0,hv⟩,?_⟩
  intro s hs
  have hz (y : traceDual n k) : traceF n ((y:K)*(s+v))=0 := by
    rw [mul_add,traceF_add h2,← hs.2 y,← hv y]
    linear_combination l y*h2
  rcases (traceDual_annihilator n (by omega) hcard k (s+v) hk).mp hz with h | h
  · linear_combination h-v*h2
  · have hh := congrArg (fun x : K => traceF n (x*w)) h
    change traceF n ((s+v)*w)=traceF n (k*w) at hh
    rw [add_mul,traceF_add h2,hs.1,hv0,hw',add_zero] at hh
    exact (zero_ne_one hh).elim

-- Faithful quotient comparison using actual trace-dual evaluations.
theorem traceDual_rep_eq_iff [Fintype K] (n : ℕ) (hn : 0<n)
    (hcard : Fintype.card K=2^n) (k v w : K) (hk : k≠0) :
    (∀ y : traceDual n k, traceF n ((y:K)*v)=traceF n ((y:K)*w)) ↔
      artinSchreier k v=artinSchreier k w := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  rw [artinSchreier_eq_iff,← traceDual_annihilator n hn hcard k (v+w) hk]
  constructor
  · intro he y
    rw [mul_add,traceF_add h2,he y]
    linear_combination traceF n ((y:K)*w)*h2
  · intro he y
    have hh := he y
    rw [mul_add,traceF_add h2] at hh
    linear_combination hh-traceF n ((y:K)*w)*h2

-- The normalized representatives form an additive lift of any
-- binary-valued additive family of characters on traceDual.
theorem traceDual_additive_lift [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (L : K →+ (traceDual n k →+ K)) (hbit : ∀ a y, bit (L a y)) :
    ∃ g : K →+ K, ∀ a y, L a y=traceF n ((y:K)*g a) := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  obtain ⟨w,hw⟩ := trace_pairing_nonzero n (by omega) hcard k hk
  have hex (a : K) : ∃ v : K,
      (traceF n (v*w)=0 ∧ ∀ y : traceDual n k, L a y=traceF n ((y:K)*v)) ∧
      ∀ s : K, (traceF n (s*w)=0 ∧
        ∀ y : traceDual n k, L a y=traceF n ((y:K)*s)) → s=v :=
    traceDual_character_normalized n hn hcard k w hk hw (L a) (hbit a)
  choose g hg huniq using hex
  have hg0 : g 0=0 := by
    symm
    apply huniq 0 0
    constructor
    · simp [traceF]
    · intro y
      simp [traceF]
  have hga (a b : K) : g (a+b)=g a+g b := by
    symm
    apply huniq (a+b) (g a+g b)
    constructor
    · rw [add_mul,traceF_add h2,(hg a).1,(hg b).1,add_zero]
    · intro y
      rw [map_add,AddMonoidHom.add_apply,(hg a).2 y,(hg b).2 y,mul_add,traceF_add h2]
  exact ⟨{ toFun := g, map_zero' := hg0, map_add' := hga },fun a y => (hg a).2 y⟩

-- Joint-image theorem in the actual observation-space dual.
theorem joint_translation_traceDual [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (L : K →+ (traceDual n k →+ K)) (hbit : ∀ a y, bit (L a y))
    (hj : ∀ a b, cubeB a b=k → ∃ t : K,
      (∀ y : traceDual n k, L a y=traceF n ((y:K)*cubeB a t)) ∧
      (∀ y : traceDual n k, L b y=traceF n ((y:K)*cubeB b t))) :
    ∃! t : K, ∀ a (y : traceDual n k),
      L a y=traceF n ((y:K)*cubeB a t) := by
  obtain ⟨g,hg⟩ := traceDual_additive_lift n hn hcard k hk L hbit
  have he (a b : K) (hab : cubeB a b=k) :
      ∃ t : K, artinSchreier k (cubeB a t)=artinSchreier k (g a) ∧
        artinSchreier k (cubeB b t)=artinSchreier k (g b) := by
    obtain ⟨t,ha,hb⟩ := hj a b hab
    refine ⟨t,?_,?_⟩
    · apply (traceDual_rep_eq_iff n (by omega) hcard k _ _ hk).mp
      intro y
      exact (ha y).symm.trans (hg a y)
    · apply (traceDual_rep_eq_iff n (by omega) hcard k _ _ hk).mp
      intro y
      exact (hb y).symm.trans (hg b y)
  obtain ⟨t,ht,hu⟩ := joint_translation_additive_lift n hn hcard k hk g he
  refine ⟨t,?_,?_⟩
  · intro a y
    exact (hg a y).trans ((traceDual_rep_eq_iff n (by omega) hcard k _ _ hk).mpr (ht a) y)
  · intro s hs
    apply hu s
    intro a
    apply (traceDual_rep_eq_iff n (by omega) hcard k _ _ hk).mp
    intro y
    exact (hg a y).symm.trans (hs a y)

-- Saturation is equivalent to the reference second difference being constant.
def saturatedPair [Fintype K] (n : ℕ) (k : K)
    (u v : K × traceDual n k) : Prop :=
  signedCorrelation (referenceLift n k) u v =
    (Fintype.card (K × traceDual n k) : ℤ) ∨
  signedCorrelation (referenceLift n k) u v =
    -(Fintype.card (K × traceDual n k) : ℤ)

theorem saturated_of_mixed_zero [Fintype K] (n : ℕ)
    (hcard : Fintype.card K=2^n) (k a b : K)
    (c d : traceDual n k)
    (hab : cubeB a b=0 ∨ cubeB a b=k)
    (hm : ∀ x, mixedLinear n a b (c:K) (d:K) x=0) :
    saturatedPair n k (a,c) (b,d) := by
  have he (z : K × traceDual n k) :
      secondDifference (referenceLift n k) (a,c) (b,d) z=
        mixedConstant n a b (c:K) (d:K) := by
    rcases z with ⟨x,y⟩
    rw [reference_second_reduced n k a b x y c d hab,hm x,add_zero]
  have hb := secondDifference_bit (referenceLift n k)
    (referenceLift_bit n hcard k) (a,c) (b,d) (0,0)
  rw [he] at hb
  rcases hb with h | h
  · exact Or.inl ((signedCorrelation_pos_iff (referenceLift n k) (a,c) (b,d)).mpr
      (fun z => (he z).trans h))
  · exact Or.inr ((signedCorrelation_neg_iff (referenceLift n k)
      (referenceLift_bit n hcard k) (a,c) (b,d)).mpr
      (fun z => (he z).trans h))

theorem saturated_pure_x [Fintype K] (n : ℕ)
    (hcard : Fintype.card K=2^n) (k a b : K)
    (hab : cubeB a b=k) :
    saturatedPair n k (a,0) (b,0) := by
  apply saturated_of_mixed_zero n hcard k a b 0 0 (Or.inr hab)
  intro x
  simp [mixedLinear,traceF]

theorem saturated_pure_y [Fintype K] (n : ℕ)
    (hcard : Fintype.card K=2^n) (k : K) (c d : traceDual n k) :
    saturatedPair n k (0,c) (0,d) := by
  apply saturated_of_mixed_zero n hcard k 0 0 c d
  · left
    simp [cubeB]
  · intro x
    simp [mixedLinear,cubeB,traceF]

-- The mixed-linear expression is the pairing with the joint image,
-- with the two dual coordinates reversed as in manuscript Section 3.
theorem mixedLinear_pairing (n : ℕ) (k a b x : K)
    (c d : traceDual n k) :
    mixedLinear n a b (c:K) (d:K) x=
      traceF n ((d:K)*cubeB a x)+traceF n ((c:K)*cubeB b x) := by
  unfold mixedLinear
  rw [traceF_add (CharP.cast_eq_zero K 2),add_comm]

-- Extract the cross-block annihilation constraint using saturation
-- of the mixed probe and the corresponding pure singular-x probe.
theorem saturated_cross_constraint [Fintype K] (n : ℕ)
    (hcard : Fintype.card K=2^n) (k : K)
    (A : (K × traceDual n k) → (K × traceDual n k) → K)
    (hL : ∀ u v w, A (u+v) w=A u w+A v w)
    (hR : ∀ u v w, A u (v+w)=A u v+A u w)
    (hsym : ∀ u v, A u v=A v u)
    (hvan : ∀ u v, saturatedPair n k u v → A u v=0)
    (a b : K) (c d : traceDual n k) (hab : cubeB a b=k)
    (hm : ∀ x, mixedLinear n a b (c:K) (d:K) x=0) :
    A (a,0) (0,d)+A (b,0) (0,c)=0 := by
  have hx := hvan (a,0) (b,0) (saturated_pure_x n hcard k a b hab)
  have hy := hvan (0,c) (0,d) (saturated_pure_y n hcard k c d)
  have hz := hvan (a,c) (b,d)
    (saturated_of_mixed_zero n hcard k a b c d (Or.inr hab) hm)
  have he : A ((a,0)+(0,c)) ((b,0)+(0,d))=0 := by
    simpa using hz
  rw [hL,hR,hR,hx,hy,zero_add,add_zero,hsym (0,c) (b,0)] at he
  exact he

-- The trace adjoint of H_0(z)=z^2+kz. Express the inverse Frobenius
-- by its (n-1)-fold iterate, valid on the actual finite field.
def artinAdj (n : ℕ) (k u : K) : K := u^(2^(n-1))+k*u

theorem trace_frobenius_invariant [Fintype K] (n : ℕ)
    (hcard : Fintype.card K=2^n) (j : ℕ) (x : K) :
    traceF n (x^(2^j))=traceF n x := by
  have hp (z : K) : z^(2^n)=z := by
    rw [← hcard]
    exact FiniteField.pow_card z
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_mul,traceF_square n hp,ih]

theorem trace_artinAdj [Fintype K] (n : ℕ)
    (hn : 0<n) (hcard : Fintype.card K=2^n) (k u x : K) :
    traceF n (u*artinSchreier k x)=traceF n (artinAdj n k u*x) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hp (z : K) : z^(2^n)=z := by
    rw [← hcard]
    exact FiniteField.pow_card z
  have he : (u*x^2)^(2^(n-1))=u^(2^(n-1))*x := by
    rw [mul_pow,← pow_mul]
    have hh : 2*(2:ℕ)^(n-1)=2^n := by
      calc
        2*(2:ℕ)^(n-1)=2^(n-1)*2 := Nat.mul_comm _ _
        _ = 2^((n-1)+1) := (pow_succ _ _).symm
        _ = 2^n := by congr 1; omega
    rw [hh,hp]
  have ht : traceF n (u*x^2)=traceF n (u^(2^(n-1))*x) := by
    rw [← he,trace_frobenius_invariant n hcard]
  unfold artinSchreier artinAdj
  rw [mul_add,add_mul,traceF_add h2,traceF_add h2,ht]
  congr 1
  ring_nf

-- Pairing a hypothetical failed joint-image equation with u supplies
-- an explicit dual witness that annihilates every joint translation.
def jointWitnessD [Fintype K] (n : ℕ) (hn : 0<n)
    (hcard : Fintype.card K=2^n) (k b u : K) : traceDual n k :=
  ⟨artinAdj n k (u*b^2),by
    change traceF n (artinAdj n k (u*b^2)*k)=0
    rw [← trace_artinAdj n hn hcard]
    have hz := (artinSchreier_kernel k k).mpr (Or.inr rfl)
    rw [hz,mul_zero]
    simp [traceF]⟩

theorem jointWitness_pairing [Fintype K] (n : ℕ) (hn : 0<n)
    (hcard : Fintype.card K=2^n) (k a b u v w : K) :
    traceF n ((jointWitnessD n hn hcard k b u:K)*v)+
      traceF n ((jointWitnessD n hn hcard k a u:K)*w)=
      traceF n (u*(b^2*artinSchreier k v+a^2*artinSchreier k w)) := by
  change traceF n (artinAdj n k (u*b^2)*v)+
    traceF n (artinAdj n k (u*a^2)*w)=_
  rw [← trace_artinAdj n hn hcard,← trace_artinAdj n hn hcard,
    ← traceF_add (CharP.cast_eq_zero K 2)]
  apply congrArg (traceF n)
  ring

-- Converse separation for the actual mixed directions. No abstract
-- double-annihilator theorem is needed.
theorem joint_image_from_cross_constraint [Fintype K] (n : ℕ) (hn : 0<n)
    (hcard : Fintype.card K=2^n) (k a b v w : K) (hk : k≠0)
    (hab : cubeB a b=k)
    (hc : ∀ c d : traceDual n k,
      (∀ x, mixedLinear n a b (c:K) (d:K) x=0) →
      traceF n ((d:K)*v)+traceF n ((c:K)*w)=0) :
    ∃ t : K, artinSchreier k (cubeB a t)=artinSchreier k v ∧
      artinSchreier k (cubeB b t)=artinSchreier k w := by
  apply (joint_quotient_image_iff a b k v w hk hab).mpr
  by_contra hne
  obtain ⟨u,hu⟩ := trace_pairing_nonzero n hn hcard
    (b^2*artinSchreier k v+a^2*artinSchreier k w) hne
  let d := jointWitnessD n hn hcard k b u
  let c := jointWitnessD n hn hcard k a u
  have hm (x : K) : mixedLinear n a b (c:K) (d:K) x=0 := by
    rw [mixedLinear_pairing]
    change traceF n ((jointWitnessD n hn hcard k b u:K)*cubeB a x)+
      traceF n ((jointWitnessD n hn hcard k a u:K)*cubeB b x)=0
    rw [jointWitness_pairing]
    have hz := (joint_representatives_iff a b k (cubeB a x) (cubeB b x)
      hk hab).mp ⟨x,rfl,rfl⟩
    rw [hz,mul_zero]
    simp [traceF]
  have he := hc c d hm
  change traceF n ((jointWitnessD n hn hcard k b u:K)*v)+
    traceF n ((jointWitnessD n hn hcard k a u:K)*w)=0 at he
  rw [jointWitness_pairing,hu] at he
  exact one_ne_zero he

-- Classify the mixed block of any binary alternating polar annihilating
-- saturated probes, using the certified joint-image theorem.
theorem saturated_cross_translation [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (A : (K × traceDual n k) → (K × traceDual n k) → K)
    (hbit : ∀ u v, bit (A u v))
    (hL : ∀ u v w, A (u+v) w=A u w+A v w)
    (hR : ∀ u v w, A u (v+w)=A u v+A u w)
    (hsym : ∀ u v, A u v=A v u)
    (hvan : ∀ u v, saturatedPair n k u v → A u v=0) :
    ∃! t : K, ∀ a (y : traceDual n k),
      A (a,0) (0,y)=traceF n ((y:K)*cubeB a t) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  let L : K →+ (traceDual n k →+ K) :=
    { toFun := fun a =>
        { toFun := fun y => A (a,0) (0,y)
          map_zero' := by
            have he := hR (a,0) 0 0
            rw [add_zero] at he
            exact add_left_cancel (he.symm.trans (add_zero _).symm)
          map_add' := by
            intro y z
            have he := hR (a,0) (0,y) (0,z)
            simpa using he }
      map_zero' := by
        ext y
        change A (0,0) (0,y)=0
        have he := hL 0 0 (0,y)
        rw [add_zero] at he
        exact add_left_cancel (he.symm.trans (add_zero _).symm)
      map_add' := by
        intro a b
        ext y
        change A (a+b,0) (0,y)=A (a,0) (0,y)+A (b,0) (0,y)
        have he := hL (a,0) (b,0) (0,y)
        simpa using he }
  have hb : ∀ a y, bit (L a y) := fun a y => hbit (a,0) (0,y)
  obtain ⟨g,hg⟩ := traceDual_additive_lift n hn hcard k hk L hb
  have hj (a b : K) (hab : cubeB a b=k) :
      ∃ t : K, (∀ y : traceDual n k, L a y=traceF n ((y:K)*cubeB a t)) ∧
        (∀ y : traceDual n k, L b y=traceF n ((y:K)*cubeB b t)) := by
    have hc (c d : traceDual n k)
        (hm : ∀ x, mixedLinear n a b (c:K) (d:K) x=0) :
        traceF n ((d:K)*g a)+traceF n ((c:K)*g b)=0 := by
      rw [← hg a d,← hg b c]
      exact saturated_cross_constraint n hcard k A hL hR hsym hvan a b c d hab hm
    obtain ⟨t,ha,hb'⟩ := joint_image_from_cross_constraint n (by omega) hcard k
      a b (g a) (g b) hk hab hc
    refine ⟨t,?_,?_⟩
    · intro y
      exact (hg a y).trans ((traceDual_rep_eq_iff n (by omega) hcard k _ _ hk).mpr ha.symm y)
    · intro y
      exact (hg b y).trans ((traceDual_rep_eq_iff n (by omega) hcard k _ _ hk).mpr hb'.symm y)
  exact joint_translation_traceDual n hn hcard k hk L hb hj

-- Necessity direction of the saturated polar classification, on the
-- actual observation domain rather than an abstract block matrix.
theorem saturated_polar_classification_forward [Fintype K] (n : ℕ)
    (hn : 7 ≤ n) (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (A : (K × traceDual n k) → (K × traceDual n k) → K)
    (hbit : ∀ u v, bit (A u v))
    (hL : ∀ u v w, A (u+v) w=A u w+A v w)
    (hR : ∀ u v w, A u (v+w)=A u v+A u w)
    (hsym : ∀ u v, A u v=A v u)
    (halt : ∀ u, A u u=0)
    (hvan : ∀ u v, saturatedPair n k u v → A u v=0) :
    ∃ s e t : K, traceF n (s*k)=0 ∧ bit e ∧
      ∀ (a b : K) (c d : traceDual n k),
        A (a,c) (b,d)=traceF n (s*cubeB a b)+
          e*traceF n ((k⁻¹)^3*(a^8*b+a*b^8))+
          traceF n ((d:K)*cubeB a t)+traceF n ((c:K)*cubeB b t) := by
  let B (a b : K) := A (a,0) (b,0)
  have hBL (a x b : K) : B (a+x) b=B a b+B x b := by
    have he := hL (a,0) (x,0) (b,0)
    simpa [B] using he
  have hBR (a b x : K) : B a (b+x)=B a b+B a x := by
    have he := hR (a,0) (b,0) (x,0)
    simpa [B] using he
  obtain ⟨s,e,hs,he,hB⟩ := hypothesisQ_scalar n hn hcard k hk B
    (fun a b => hbit (a,0) (b,0)) hBL hBR
    (fun a b => hsym (a,0) (b,0)) (fun a => halt (a,0))
    (fun a b hab => hvan (a,0) (b,0) (saturated_pure_x n hcard k a b hab))
  obtain ⟨t,ht,_⟩ := saturated_cross_translation n hn hcard k hk A hbit hL hR hsym hvan
  refine ⟨s,e,t,hs,he,?_⟩
  intro a b c d
  have hy := hvan (0,c) (0,d) (saturated_pure_y n hcard k c d)
  have hsplit : A (a,c) (b,d)=A ((a,0)+(0,c)) ((b,0)+(0,d)) := by simp
  rw [hsplit,hL,hR,hR,hy,add_zero,hsym (0,c) (b,0),ht a d,ht b c]
  have hx := hB a b
  change A (a,0) (b,0)=_ at hx
  rw [hx]

-- Both tests are necessary since a zero correlation cannot have full magnitude.
theorem saturatedPair_iff [Fintype K] (n : ℕ) (hn : 0<n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (a b : K) (c d : traceDual n k) :
    saturatedPair n k (a,c) (b,d) ↔
      (cubeB a b=0 ∨ cubeB a b=k) ∧
      (∀ x : K, mixedLinear n a b (c:K) (d:K) x=0) := by
  classical
  constructor
  · intro hs
    by_contra h
    have hz := reference_correlation_formula n hn hcard k hk a b c d
    unfold referenceExpected at hz
    rw [if_neg h] at hz
    have hp : 0 < Fintype.card (K × traceDual n k) := Fintype.card_pos
    unfold saturatedPair at hs
    rw [hz] at hs
    omega
  · exact fun h => saturated_of_mixed_zero n hcard k a b c d h.1 h.2

theorem saturated_scalar_vanish [Fintype K] (n : ℕ)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (a b s e : K) (hs : traceF n (s*k)=0)
    (hab : cubeB a b=0 ∨ cubeB a b=k) :
    traceF n (s*cubeB a b)+e*traceF n ((k⁻¹)^3*(a^8*b+a*b^8))=0 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  rcases hab with h | h
  · have hz : a^8*b+a*b^8=0 :=
      (ninth_polar h2 0 a b).symm.trans
        (xOffset_dependent_second_zero (fun x : K => x^9) 0 a b h)
    rw [h,hz]
    simp [traceF]
  · have hp (x : K) : x^(2^n)=x := by
      rw [← hcard]
      exact FiniteField.pow_card x
    rw [h,hs,ninth_singular_trace h2 n hp k a b hk h,mul_zero,add_zero]

theorem saturated_polar_classification_iff [Fintype K] (n : ℕ)
    (hn : 7 ≤ n) (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (A : (K × traceDual n k) → (K × traceDual n k) → K)
    (hbit : ∀ u v, bit (A u v))
    (hL : ∀ u v w, A (u+v) w=A u w+A v w)
    (hR : ∀ u v w, A u (v+w)=A u v+A u w)
    (hsym : ∀ u v, A u v=A v u)
    (halt : ∀ u, A u u=0) :
    (∀ u v, saturatedPair n k u v → A u v=0) ↔
    ∃ s e t : K, traceF n (s*k)=0 ∧ bit e ∧
      ∀ (a b : K) (c d : traceDual n k),
        A (a,c) (b,d)=traceF n (s*cubeB a b)+
          e*traceF n ((k⁻¹)^3*(a^8*b+a*b^8))+
          traceF n ((d:K)*cubeB a t)+traceF n ((c:K)*cubeB b t) := by
  constructor
  · exact saturated_polar_classification_forward n hn hcard k hk A hbit hL hR hsym halt
  · rintro ⟨s,e,t,hs,_,hA⟩ ⟨a,c⟩ ⟨b,d⟩ hsat
    obtain ⟨hab,hm⟩ := (saturatedPair_iff n (by omega) hcard k hk a b c d).mp hsat
    rw [hA,saturated_scalar_vanish n hcard k hk a b s e hs hab,zero_add,
      ← mixedLinear_pairing n k a b t c d,hm t]

-- Isolate the two scalar parameters by specializing the joint coefficient
-- comparison to the zero left-hand map.
theorem scalar_polar_zero_parameters [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k c e : K) (hk : k≠0)
    (he : ∀ a b : K, traceF n (c*cubeB a b)+
      e*traceF n ((k⁻¹)^3*(a^8*b+a*b^8))=0) :
    c=0 ∧ e=0 := by
  let z : Fin n → K := fun _ => 0
  let m : Fin n → K := fun i => c^(2^i.val)
  have htrace (a b : K) : traceF n (c*cubeB a b)=
      ∑ i : Fin n,m i*(cubeB a b)^(2^i.val) := by
    unfold traceF
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [mul_pow,m]
  have hE (a b : K) :
      b^2*(∑ i : Fin n,z i*a^(2^i.val))+
        a^2*(∑ i : Fin n,z i*b^(2^i.val))=
        (∑ i : Fin n,m i*(cubeB a b)^(2^i.val))+
        e*traceF n ((k⁻¹)^3*(a^8*b+a*b^8)) := by
    rw [← htrace]
    simpa [z] using (he a b).symm
  have hc := joint_coefficient_equality n hn hcard z m e ((k⁻¹)^3) hE
  obtain ⟨hv,_,_,hm0,_⟩ := joint_coefficient_support n hn z m
    ((k⁻¹)^3) e (pow_ne_zero _ (inv_ne_zero hk)) hc
  exact ⟨by simpa [m,z] using hm0,hv⟩

-- The restricted trace coefficient, one binary choice, and a translation.
def explicitPolar (n : ℕ) (k : K) (p : traceDual n k × Bool × K)
    (u v : K × traceDual n k) : K :=
  traceF n ((p.1:K)*cubeB u.1 v.1)+
    (if p.2.1 then (1:K) else 0)*traceF n ((k⁻¹)^3*(u.1^8*v.1+u.1*v.1^8))+
    traceF n ((v.2:K)*cubeB u.1 p.2.2)+traceF n ((u.2:K)*cubeB v.1 p.2.2)

theorem explicitPolar_injective [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    Function.Injective (explicitPolar n k) := by
  rintro ⟨s,e,t⟩ ⟨r,f,w⟩ h
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  let E := if e then (1:K) else 0
  let F := if f then (1:K) else 0
  have hzero : traceF n (0:K)=0 := by simp [traceF]
  have hscalar (a b : K) :
      traceF n (((s:K)+(r:K))*cubeB a b)+
        (E+F)*traceF n ((k⁻¹)^3*(a^8*b+a*b^8))=0 := by
    have hx := congrFun (congrFun h (a,0)) (b,0)
    have hcoe : ((0 : traceDual n k):K)=0 := rfl
    simp only [explicitPolar,hcoe,zero_mul,hzero,add_zero] at hx
    rw [add_mul,traceF_add h2]
    dsimp only [E,F]
    linear_combination hx + (traceF n ((r:K)*cubeB a b)+
      (if f then (1:K) else 0)*traceF n ((k⁻¹)^3*(a^8*b+a*b^8)))*h2
  obtain ⟨hs,he⟩ := scalar_polar_zero_parameters n hn hcard k
    ((s:K)+(r:K)) (E+F) hk hscalar
  have hsr : s=r := Subtype.ext (show (s:K)=(r:K) by linear_combination hs-(r:K)*h2)
  have hEF : E=F := by linear_combination he-F*h2
  have hef : e=f := by
    change (if e then (1:K) else 0)=(if f then 1 else 0) at hEF
    cases e <;> cases f <;> first | rfl | simp at hEF
  have htw : t=w := by
    apply translation_parameter_injective n hn hcard k t w
    intro a
    apply (traceDual_rep_eq_iff n (by omega) hcard k _ _ hk).mp
    intro y
    have hx := congrFun (congrFun h (a,0)) (0,y)
    simpa [explicitPolar,hzero,cubeB] using hx
  exact Prod.ext hsr (Prod.ext hef htw)

theorem explicitPolar_range_card [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    Nat.card (Set.range (explicitPolar n k))=2^(2*n) := by
  rw [← Nat.card_congr (Equiv.ofInjective _ (explicitPolar_injective n hn hcard k hk)),
    Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_prod,
    traceDual_card n (by omega) hcard k hk,Fintype.card_bool,hcard]
  rw [← mul_assoc,← pow_succ,← pow_add]
  congr 1
  omega

-- Intrinsic conditions on the actual observation domain.
def saturatedPolars [Fintype K] (n : ℕ) (k : K) :
    Set ((K × traceDual n k) → (K × traceDual n k) → K) :=
  {A | (∀ u v, bit (A u v)) ∧
       (∀ u v w, A (u+v) w=A u w+A v w) ∧
       (∀ u v w, A u (v+w)=A u v+A u w) ∧
       (∀ u v, A u v=A v u) ∧
       (∀ u, A u u=0) ∧
       (∀ u v, saturatedPair n k u v → A u v=0)}

theorem explicitPolar_mem [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (p : traceDual n k × Bool × K) :
    explicitPolar n k p ∈ saturatedPolars n k := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hb (x : K) : bit (traceF n x) := by
    apply traceF_bit h2
    intro z
    rw [← hcard]
    exact FiniteField.pow_card z
  have he : bit (if p.2.1 then (1:K) else 0) := by
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hbit (u v : K × traceDual n k) : bit (explicitPolar n k p u v) := by
    unfold explicitPolar
    refine bit_add _ _ ?_ (hb _)
    refine bit_add _ _ ?_ (hb _)
    refine bit_add _ _ (hb _) ?_
    rcases he with hz | ho
    · rw [hz,zero_mul]
      exact Or.inl rfl
    · rw [ho,one_mul]
      exact hb _
  have hc (a b : K) : cubeB a b=cubeB b a := by unfold cubeB; ring
  have hsym (u v : K × traceDual n k) :
      explicitPolar n k p u v=explicitPolar n k p v u := by
    have h9 : u.1^8*v.1+u.1*v.1^8=v.1^8*u.1+v.1*u.1^8 := by ring
    unfold explicitPolar
    rw [hc u.1 v.1,h9] <;> ring
  have hL (u v w : K × traceDual n k) :
      explicitPolar n k p (u+v) w=explicitPolar n k p u w+explicitPolar n k p v w := by
    have hl (a b t : K) : cubeB (a+b) t=cubeB a t+cubeB b t := by
      rw [hc (a+b) t,cubeB_add_right,hc t a,hc t b]
    have h9 (a b x : K) :
        (a+b)^8*x+(a+b)*x^8=(a^8*x+a*x^8)+(b^8*x+b*x^8) := by
      rw [show (a+b)^8=a^8+b^8 from pow_two_pow_add h2 3 a b]
      ring
    rcases u with ⟨a,c⟩
    rcases v with ⟨b,d⟩
    rcases w with ⟨x,y⟩
    change explicitPolar n k p (a+b,c+d) (x,y)=_
    have hcd : ((c+d : traceDual n k):K)=(c:K)+(d:K) := rfl
    simp only [explicitPolar,hcd,hl,h9]
    simp only [mul_add,add_mul,traceF_add h2] <;> ring
  have hR (u v w : K × traceDual n k) :
      explicitPolar n k p u (v+w)=explicitPolar n k p u v+explicitPolar n k p u w := by
    rw [hsym u (v+w),hL,hsym v u,hsym w u]
  have halt (u : K × traceDual n k) : explicitPolar n k p u u=0 := by
    have hc0 : cubeB u.1 u.1=0 := by
      unfold cubeB
      linear_combination u.1^3*h2
    have h9 : u.1^8*u.1+u.1*u.1^8=0 := by linear_combination u.1^9*h2
    have hz : traceF n (0:K)=0 := by simp [traceF]
    simp only [explicitPolar,hc0,h9,mul_zero,hz,zero_add]
    linear_combination traceF n ((u.2:K)*cubeB u.1 p.2.2)*h2
  refine ⟨hbit,hL,hR,hsym,halt,?_⟩
  rintro ⟨a,c⟩ ⟨b,d⟩ hsat
  obtain ⟨hab,hm⟩ := (saturatedPair_iff n (by omega) hcard k hk a b c d).mp hsat
  change traceF n ((p.1:K)*cubeB a b)+
    (if p.2.1 then (1:K) else 0)*traceF n ((k⁻¹)^3*(a^8*b+a*b^8))+
    traceF n ((d:K)*cubeB a p.2.2)+traceF n ((c:K)*cubeB b p.2.2)=0
  rw [saturated_scalar_vanish n hcard k hk a b (p.1:K) _ p.1.property hab,zero_add,
    ← mixedLinear_pairing n k a b p.2.2 c d,hm p.2.2]

theorem saturatedPolars_eq_range [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    saturatedPolars n k=Set.range (explicitPolar n k) := by
  apply Set.ext
  intro A
  constructor
  · rintro ⟨hb,hL,hR,hsym,halt,hvan⟩
    obtain ⟨s,e,t,hs,he,hA⟩ := saturated_polar_classification_forward
      n hn hcard k hk A hb hL hR hsym halt hvan
    rcases he with h | h
    · refine ⟨(⟨s,hs⟩,false,t),?_⟩
      subst e
      funext u v
      exact (hA u.1 v.1 u.2 v.2).symm
    · refine ⟨(⟨s,hs⟩,true,t),?_⟩
      subst e
      funext u v
      exact (hA u.1 v.1 u.2 v.2).symm
  · rintro ⟨p,rfl⟩
    exact explicitPolar_mem n hn hcard k hk p

theorem saturatedPolars_card_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) :
    Nat.card (saturatedPolars n k)=2^(2*n) := by
  rw [hpol]
  exact explicitPolar_range_card n hn hcard k hk

theorem saturatedPolars_card [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    Nat.card (saturatedPolars n k)=2^(2*n) := by
  exact saturatedPolars_card_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk)

def saturatedPolarGroup [Fintype K] (n : ℕ) (k : K) :
    AddSubgroup ((K × traceDual n k) → (K × traceDual n k) → K) where
  carrier := saturatedPolars n k
  zero_mem' := by
    simp [saturatedPolars,bit]
  add_mem' := by
    intro A B ha hb
    rcases ha with ⟨ab,al,ar,asym,aa,av⟩
    rcases hb with ⟨bb,bl,br,bsym,ba,bv⟩
    refine ⟨fun u v => bit_add _ _ (ab u v) (bb u v),?_,?_,?_,?_,?_⟩
    · intro u v w
      simp only [Pi.add_apply,al,bl] <;> abel
    · intro u v w
      simp only [Pi.add_apply,ar,br] <;> abel
    · intro u v
      exact congrArg₂ (· + ·) (asym u v) (bsym u v)
    · intro u
      simp only [Pi.add_apply,aa,ba,zero_add]
    · intro u v h
      simp only [Pi.add_apply,av u v h,bv u v h,zero_add]
  neg_mem' := by
    intro A ha
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    have hneg : -A=A := by
      funext u v
      change -(A u v)=A u v
      linear_combination -(A u v)*h2
    rw [hneg]
    exact ha

-- Scalar multiplication on this subgroup is the canonical binary action.
def saturatedPolarModule [Fintype K] (n : ℕ) (k : K) :
    Module (ZMod 2) (saturatedPolarGroup n k) :=
  AddCommGroup.zmodModule (by
    intro A
    rw [two_smul]
    apply Subtype.ext
    funext u v
    change (A.val u v)+(A.val u v)=0
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    linear_combination (A.val u v)*h2)

theorem saturatedPolar_finrank_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) :
    letI := saturatedPolarModule n k
    Module.finrank (ZMod 2) (saturatedPolarGroup n k)=2*n := by
  letI := saturatedPolarModule n k
  have hc : Nat.card (saturatedPolarGroup n k)=2^(2*n) :=
    saturatedPolars_card_fromPolars n hn hcard k hk hpol
  have hp : 2 ^ Module.finrank (ZMod 2) (saturatedPolarGroup n k) =
      (2:ℕ)^(2*n) := by
    have ht : Nat.card (saturatedPolarGroup n k) =
        Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) (saturatedPolarGroup n k) :=
      Module.natCard_eq_pow_finrank
    rw [hc,Nat.card_eq_fintype_card,ZMod.card] at ht
    exact ht.symm
  exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective hp

theorem saturatedPolar_finrank [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    letI := saturatedPolarModule n k
    Module.finrank (ZMod 2) (saturatedPolarGroup n k)=2*n := by
  exact saturatedPolar_finrank_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk)

-- A concrete primitive of each allowed polar.
def quadraticPart (n : ℕ) (k : K) (p : traceDual n k × Bool × K)
    (z : K × traceDual n k) : K :=
  traceF n ((p.1:K)*z.1^3)+
    (if p.2.1 then (1:K) else 0)*traceF n ((k⁻¹)^3*z.1^9)+
    crossOffset n k p.2.2 z

theorem quadraticPart_bit [Fintype K] (n : ℕ) (hcard : Fintype.card K=2^n)
    (k : K) (p : traceDual n k × Bool × K) (z : K × traceDual n k) :
    bit (quadraticPart n k p z) := by
  have hb (x : K) : bit (traceF n x) := by
    apply traceF_bit (CharP.cast_eq_zero K 2)
    intro v
    rw [← hcard]
    exact FiniteField.pow_card v
  unfold quadraticPart crossOffset
  refine bit_add _ _ (bit_add _ _ (hb _) ?_) (hb _)
  split
  · rw [one_mul]
    exact hb _
  · rw [zero_mul]
    exact Or.inl rfl

theorem quadraticPart_polar (n : ℕ) (k : K) (p : traceDual n k × Bool × K)
    (u v : K × traceDual n k) :
    secondDifference (quadraticPart n k p) u v 0=explicitPolar n k p u v := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  rcases p with ⟨s,e,t⟩
  rcases u with ⟨a,c⟩
  rcases v with ⟨b,d⟩
  have hz : quadraticPart n k (s,e,t) 0=0 := by
    simp [quadraticPart,crossOffset,cubeB,traceF]
  simp only [secondDifference,zero_add,hz,add_zero]
  have h3 : traceF n ((s:K)*(a+b)^3)+traceF n ((s:K)*a^3)+
      traceF n ((s:K)*b^3)=traceF n ((s:K)*cubeB a b) := by
    rw [← traceF_add h2,← traceF_add h2]
    apply congrArg (traceF n)
    unfold cubeB
    have hh := cube_polar h2 0 a b
    simp at hh
    linear_combination (s:K)*hh
  have h9 : traceF n ((k⁻¹)^3*(a+b)^9)+traceF n ((k⁻¹)^3*a^9)+
      traceF n ((k⁻¹)^3*b^9)=traceF n ((k⁻¹)^3*(a^8*b+a*b^8)) := by
    rw [← traceF_add h2,← traceF_add h2]
    apply congrArg (traceF n)
    have hh := ninth_polar h2 0 a b
    simp at hh
    linear_combination (k⁻¹)^3*hh
  have hc : crossOffset n k t (a+b,c+d)+crossOffset n k t (a,c)+
      crossOffset n k t (b,d)=traceF n ((d:K)*cubeB a t)+traceF n ((c:K)*cubeB b t) := by
    have hl : cubeB (a+b) t=cubeB a t+cubeB b t := by
      unfold cubeB
      linear_combination a*b*t*h2
    change traceF n (((c:K)+(d:K))*cubeB (a+b) t)+
      traceF n ((c:K)*cubeB a t)+traceF n ((d:K)*cubeB b t)=_
    rw [hl,← traceF_add h2,← traceF_add h2,← traceF_add h2]
    apply congrArg (traceF n)
    linear_combination ((c:K)*cubeB a t+(d:K)*cubeB b t)*h2
  change quadraticPart n k (s,e,t) (a+b,c+d)+quadraticPart n k (s,e,t) (a,c)+
    quadraticPart n k (s,e,t) (b,d)=_
  simp only [explicitPolar,quadraticPart]
  linear_combination h3+(if e then (1:K) else 0)*h9+hc

-- A choice of w with Tr(wk)=1 gives unique normalized representatives.
def offsetLinear (n : ℕ) (k w : K) (q : traceDual n w × Bool × K) :
    (K × traceDual n k) →+ K where
  toFun z := traceF n (z.1*q.2.2)+traceF n ((z.2:K)*(q.1:K))
  map_zero' := by simp [traceF]
  map_add' := by
    rintro ⟨a,c⟩ ⟨b,d⟩
    change traceF n ((a+b)*q.2.2)+traceF n (((c:K)+(d:K))*(q.1:K))=
      (traceF n (a*q.2.2)+traceF n ((c:K)*(q.1:K)))+
      (traceF n (b*q.2.2)+traceF n ((d:K)*(q.1:K)))
    simp only [add_mul,traceF_add (CharP.cast_eq_zero K 2)]
    ring

def explicitOffset (n : ℕ) (k w : K)
    (p : (traceDual n k × Bool × K) × (traceDual n w × Bool × K))
    (z : K × traceDual n k) : K :=
  quadraticPart n k p.1 z+
    ((if p.2.2.1 then (1:K) else 0)+offsetLinear n k w p.2 z)

theorem explicitOffset_polar (n : ℕ) (k w : K)
    (p : (traceDual n k × Bool × K) × (traceDual n w × Bool × K))
    (u v : K × traceDual n k) :
    secondDifference (explicitOffset n k w p) u v 0=explicitPolar n k p.1 u v := by
  unfold explicitOffset
  rw [secondDifference_add,affine_second_zero,add_zero,quadraticPart_polar]

theorem explicitOffset_injective [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k w : K) (hk : k≠0)
    (hw : traceF n (w*k)=1) :
    Function.Injective (explicitOffset n k w) := by
  rintro ⟨p,q⟩ ⟨r,s⟩ h
  have hpr : p=r := by
    apply explicitPolar_injective n hn hcard k hk
    funext u v
    have he := congrArg (fun f => secondDifference f u v 0) h
    simpa only [explicitOffset_polar] using he
  subst r
  have he (z : K × traceDual n k) :
      (if q.2.1 then (1:K) else 0)+offsetLinear n k w q z=
      (if s.2.1 then (1:K) else 0)+offsetLinear n k w s z := by
    have hx := congrFun h z
    simp only [explicitOffset] at hx
    exact add_left_cancel hx
  have hd := he 0
  simp only [map_zero,add_zero] at hd
  have hl (z : K × traceDual n k) : offsetLinear n k w q z=offsetLinear n k w s z := by
    have hx := he z
    rw [hd] at hx
    exact add_left_cancel hx
  have hbit : q.2.1=s.2.1 := by
    cases hq : q.2.1 <;> cases hs : s.2.1 <;> first | rfl | simp [hq,hs] at hd
  have hz : traceF n (0:K)=0 := by simp [traceF]
  have hx : q.2.2=s.2.2 := by
    apply trace_character_unique n (by omega) hcard
    intro x
    simpa [offsetLinear,hz] using hl (x,0)
  have hy : q.1=s.1 := by
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    have hem (y : traceDual n k) : traceF n ((y:K)*(q.1:K))=traceF n ((y:K)*(s.1:K)) := by
      simpa [offsetLinear,hz] using hl (0,y)
    have hh : (q.1:K)+(s.1:K)=0 ∨ (q.1:K)+(s.1:K)=k := by
      apply (traceDual_annihilator n (by omega) hcard k _ hk).mp
      intro y
      rw [mul_add,traceF_add h2,hem]
      linear_combination traceF n ((y:K)*(s.1:K))*h2
    rcases hh with h0 | h1
    · apply Subtype.ext
      change (q.1:K)=(s.1:K)
      linear_combination h0-(s.1:K)*h2
    · have hq : traceF n ((q.1:K)*w)=0 := q.1.property
      have hs : traceF n ((s.1:K)*w)=0 := s.1.property
      rw [mul_comm,← h1,add_mul,traceF_add h2,hq,hs,zero_add] at hw
      exact (zero_ne_one hw).elim
  exact Prod.ext rfl (Prod.ext hy (Prod.ext hbit hx))

theorem explicitOffset_range_card [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k w : K) (hk : k≠0)
    (hw : traceF n (w*k)=1) :
    Nat.card (Set.range (explicitOffset n k w))=2^(4*n) := by
  have hw0 : w≠0 := by
    intro hz
    rw [hz] at hw
    simp [traceF] at hw
  have hc (z : K) (h : z≠0) : Fintype.card (traceDual n z × Bool × K)=2^(2*n) := by
    rw [Fintype.card_prod,Fintype.card_prod,traceDual_card n (by omega) hcard z h,
      Fintype.card_bool,hcard,← mul_assoc,← pow_succ,← pow_add]
    congr 1
    omega
  rw [← Nat.card_congr (Equiv.ofInjective _ (explicitOffset_injective n hn hcard k w hk hw)),
    Nat.card_eq_fintype_card,Fintype.card_prod,hc k hk,hc w hw0,← pow_add]
  congr 1
  omega

theorem explicitOffset_compatible [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k w : K) (hk : k≠0)
    (p : (traceDual n k × Bool × K) × (traceDual n w × Bool × K)) :
    sameSignature (fun z => referenceLift n k z+explicitOffset n k w p z)
      (referenceLift n k) := by
  let e := if p.1.2.1 then (1:K) else 0
  let d := if p.2.2.1 then (1:K) else 0
  let h (x : K) := traceF n ((p.1.1:K)*x^3)+e*traceF n ((k⁻¹)^3*x^9)
  have hb (x : K) : bit (h x) := by
    have hz : traceF n (0:K)=0 := by simp [traceF]
    simpa [h,e,quadraticPart,crossOffset,hz] using
      quadraticPart_bit n hcard k p.1 (x,0)
  have he : bit e := by
    unfold e
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hc : classified n k h := by
    refine ⟨0,(p.1.1:K),e,0,Or.inl rfl,he,fun _ => Or.inl rfl,p.1.1.property,?_⟩
    intro x
    simp [h]
  have hs := signature_explicit_family n hn hcard k hk h hb hc p.1.2.2
    (offsetLinear n k w p.2) d
  simpa only [explicitOffset,quadraticPart,h,e,d,add_assoc] using hs

theorem explicitOffset_bit [Fintype K] (n : ℕ) (hcard : Fintype.card K=2^n)
    (k w : K) (p : (traceDual n k × Bool × K) × (traceDual n w × Bool × K))
    (z : K × traceDual n k) :
    bit (explicitOffset n k w p z) := by
  have hb (x : K) : bit (traceF n x) := by
    apply traceF_bit (CharP.cast_eq_zero K 2)
    intro v
    rw [← hcard]
    exact FiniteField.pow_card v
  unfold explicitOffset
  refine bit_add _ _ (quadraticPart_bit n hcard k p.1 z) (bit_add _ _ ?_ ?_)
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact bit_add _ _ (hb (z.1*p.2.2.2)) (hb ((z.2:K)*(p.2.1:K)))

-- An intrinsic description independent of the choice of representative w.
def saturatedOffsetGroup [Fintype K] (n : ℕ) (k : K) :
    AddSubgroup ((K × traceDual n k) → K) where
  carrier := {f | (∀ z, bit (f z)) ∧
    (fun u v => secondDifference f u v 0) ∈ saturatedPolarGroup n k}
  zero_mem' := by
    refine ⟨fun _ => Or.inl rfl,?_⟩
    have he : (fun u v : K × traceDual n k =>
        secondDifference (0 : (K × traceDual n k) → K) u v 0)=0 := by
      funext u v
      simp [secondDifference]
    rw [he]
    exact (saturatedPolarGroup n k).zero_mem
  add_mem' := by
    intro f g hf hg
    rcases hf with ⟨bf,pf⟩
    rcases hg with ⟨bg,pg⟩
    refine ⟨fun z => bit_add _ _ (bf z) (bg z),?_⟩
    have he : (fun u v => secondDifference (f+g) u v 0)=
        (fun u v => secondDifference f u v 0)+(fun u v => secondDifference g u v 0) := by
      funext u v
      exact secondDifference_add f g u v 0
    rw [he]
    exact (saturatedPolarGroup n k).add_mem pf pg
  neg_mem' := by
    intro f hf
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    have hneg : -f=f := by
      funext z
      change -(f z)=f z
      linear_combination -(f z)*h2
    rw [hneg]
    exact hf

theorem same_polar_affine {V : Type*} [AddCommGroup V] (f g : V → K)
    (hf : ∀ z, bit (f z)) (hg : ∀ z, bit (g z))
    (hp : ∀ u v, secondDifference f u v 0=secondDifference g u v 0) :
    ∃ (d : K) (l : V →+ K), bit d ∧ (∀ z, bit (l z)) ∧
      ∀ z, f z=g z+(d+l z) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  let R (z : V) := f z+g z
  have hb (z : V) : bit (R z) := bit_add _ _ (hf z) (hg z)
  have hz (u v : V) : R (u+v)+R u+R v+R 0=0 := by
    have he : secondDifference R u v 0=0 := by
      unfold R
      rw [secondDifference_add,hp]
      linear_combination secondDifference g u v 0*h2
    simpa only [secondDifference,zero_add] using he
  let L : V →+ K :=
    { toFun := fun z => R z+R 0
      map_zero' := by linear_combination R 0*h2
      map_add' := by
        intro u v
        linear_combination hz u v-(R u+R v+R 0)*h2 }
  refine ⟨R 0,L,hb 0,fun z => bit_add _ _ (hb z) (hb 0),?_⟩
  intro z
  change f z=g z+(R 0+((f z+g z)+R 0))
  linear_combination -(g z+R 0)*h2

theorem offsetLinear_exists [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k w : K) (hk : k≠0)
    (hw : traceF n (w*k)=1) (L : (K × traceDual n k) →+ K)
    (hL : ∀ z, bit (L z)) (d : K) (hd : bit d) :
    ∃ q : traceDual n w × Bool × K,
      (if q.2.1 then (1:K) else 0)=d ∧ offsetLinear n k w q=L := by
  let X : K →+ K :=
    { toFun := fun a => L (a,0)
      map_zero' := map_zero L
      map_add' := by
        intro a b
        simpa using map_add L (a,0) (b,0) }
  let Y : traceDual n k →+ K :=
    { toFun := fun y => L (0,y)
      map_zero' := map_zero L
      map_add' := by
        intro y z
        simpa using map_add L (0,y) (0,z) }
  obtain ⟨x,hx⟩ := trace_character_exists n hn hcard X (fun a => hL (a,0))
  obtain ⟨v,⟨hv,hy⟩,_⟩ := traceDual_character_normalized n hn hcard k w hk hw Y
    (fun y => hL (0,y))
  obtain ⟨e,he⟩ : ∃ e : Bool, (if e then (1:K) else 0)=d := by
    rcases hd with h | h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  refine ⟨(⟨v,hv⟩,e,x),he,?_⟩
  apply AddMonoidHom.ext
  rintro ⟨a,y⟩
  change traceF n (a*x)+traceF n ((y:K)*v)=L (a,y)
  rw [← hx,← hy]
  change L (a,0)+L (0,y)=L (a,y)
  rw [← map_add] <;> simp

theorem saturatedOffset_eq_range_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k w : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    (hw : traceF n (w*k)=1) :
    (saturatedOffsetGroup n k : Set ((K × traceDual n k) → K))=
      Set.range (explicitOffset n k w) := by
  apply Set.ext
  intro f
  constructor
  · rintro ⟨hf,hp⟩
    change (fun u v => secondDifference f u v 0) ∈ saturatedPolars n k at hp
    rw [hpol] at hp
    obtain ⟨p,hp⟩ := hp
    have he (u v : K × traceDual n k) :
        secondDifference f u v 0=secondDifference (quadraticPart n k p) u v 0 := by
      rw [quadraticPart_polar]
      exact (congrFun (congrFun hp u) v).symm
    obtain ⟨d,L,hd,hL,heq⟩ := same_polar_affine f (quadraticPart n k p)
      hf (quadraticPart_bit n hcard k p) he
    obtain ⟨q,hq,hql⟩ := offsetLinear_exists n hn hcard k w hk hw L hL d hd
    refine ⟨(p,q),?_⟩
    funext z
    change quadraticPart n k p z+((if q.2.1 then (1:K) else 0)+offsetLinear n k w q z)=f z
    rw [hq,hql,heq z]
  · rintro ⟨p,rfl⟩
    refine ⟨explicitOffset_bit n hcard k w p,?_⟩
    change (fun u v => secondDifference (explicitOffset n k w p) u v 0) ∈ saturatedPolars n k
    simp only [explicitOffset_polar]
    exact explicitPolar_mem n hn hcard k hk p.1

theorem saturatedOffset_eq_range [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k w : K) (hk : k≠0)
    (hw : traceF n (w*k)=1) :
    (saturatedOffsetGroup n k : Set ((K × traceDual n k) → K))=
      Set.range (explicitOffset n k w) := by
  exact saturatedOffset_eq_range_fromPolars n hn hcard k w hk
    (saturatedPolars_eq_range n hn hcard k hk) hw

theorem saturatedOffset_card_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) :
    Nat.card (saturatedOffsetGroup n k)=2^(4*n) := by
  obtain ⟨w,hw⟩ := trace_pairing_nonzero n (by omega) hcard k hk
  change Nat.card (↥(saturatedOffsetGroup n k : Set ((K × traceDual n k) → K)))=_
  rw [saturatedOffset_eq_range_fromPolars n hn hcard k w hk hpol hw]
  exact explicitOffset_range_card n hn hcard k w hk hw

theorem saturatedOffset_card [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    Nat.card (saturatedOffsetGroup n k)=2^(4*n) := by
  exact saturatedOffset_card_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk)

def saturatedOffsetModule [Fintype K] (n : ℕ) (k : K) :
    Module (ZMod 2) (saturatedOffsetGroup n k) :=
  AddCommGroup.zmodModule (by
    intro A
    rw [two_smul]
    apply Subtype.ext
    funext u
    change (A.val u)+(A.val u)=0
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    linear_combination (A.val u)*h2)

theorem saturatedOffset_finrank_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) :
    letI := saturatedOffsetModule n k
    Module.finrank (ZMod 2) (saturatedOffsetGroup n k)=4*n := by
  letI := saturatedOffsetModule n k
  have hc : Nat.card (saturatedOffsetGroup n k)=2^(4*n) :=
    saturatedOffset_card_fromPolars n hn hcard k hk hpol
  have hp : 2 ^ Module.finrank (ZMod 2) (saturatedOffsetGroup n k) =
      (2:ℕ)^(4*n) := by
    have ht : Nat.card (saturatedOffsetGroup n k) =
        Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) (saturatedOffsetGroup n k) :=
      Module.natCard_eq_pow_finrank
    rw [hc,Nat.card_eq_fintype_card,ZMod.card] at ht
    exact ht.symm
  exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective hp

theorem saturatedOffset_finrank [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    letI := saturatedOffsetModule n k
    Module.finrank (ZMod 2) (saturatedOffsetGroup n k)=4*n := by
  exact saturatedOffset_finrank_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk)

-- Equation (3): the wedge space uses the actual binary observation domain.
def observationModule (n : ℕ) (k : K) : Module (ZMod 2) (K × traceDual n k) :=
  AddCommGroup.zmodModule (by
    rintro ⟨a,c⟩
    rw [two_smul]
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    apply Prod.ext
    · change a+a=0
      linear_combination a*h2
    · apply Subtype.ext
      change (c:K)+(c:K)=0
      linear_combination (c:K)*h2)

section Wedges
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

def wedgePair (x y : V) : ExteriorAlgebra.exteriorPower (ZMod 2) 2 V :=
  exteriorPower.ιMulti (ZMod 2) 2 ![x,y]

def wedgeSpan (S : V → V → Prop) :
    Submodule (ZMod 2) (ExteriorAlgebra.exteriorPower (ZMod 2) 2 V) :=
  Submodule.span (ZMod 2) {z | ∃ x y, S x y ∧ wedgePair x y=z}

theorem wedgeSpan_annihilator_iff (S : V → V → Prop)
    (f : Module.Dual (ZMod 2) (ExteriorAlgebra.exteriorPower (ZMod 2) 2 V)) :
    f ∈ (wedgeSpan S).dualAnnihilator ↔ ∀ x y, S x y → f (wedgePair x y)=0 := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h x y hxy
    exact h _ (Submodule.subset_span ⟨x,y,hxy,rfl⟩)
  · intro h
    have hle : wedgeSpan S ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,y,hxy,rfl⟩
      exact h x y hxy
    exact fun z hz => hle hz

def readWedge (ι : ZMod 2 →+* K)
    (f : Module.Dual (ZMod 2) (ExteriorAlgebra.exteriorPower (ZMod 2) 2 V)) (x y : V) : K :=
  ι (f (wedgePair x y))

theorem readWedge_injective (ι : ZMod 2 →+* K) :
    Function.Injective (readWedge (V:=V) ι) := by
  intro f g h
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change f (exteriorPower.ιMulti (ZMod 2) 2 v)=g (exteriorPower.ιMulti (ZMod 2) 2 v)
  have he : ![v 0,v 1]=v := by funext i; fin_cases i <;> rfl
  have ha : f (wedgePair (v 0) (v 1))=g (wedgePair (v 0) (v 1)) :=
    ι.injective (congrFun (congrFun h (v 0)) (v 1))
  unfold wedgePair at ha
  rwa [he] at ha

theorem readWedge_properties (ι : ZMod 2 →+* K)
    (f : Module.Dual (ZMod 2) (ExteriorAlgebra.exteriorPower (ZMod 2) 2 V)) :
    (∀ u v, bit (readWedge ι f u v)) ∧
    (∀ u v w, readWedge ι f (u+v) w=readWedge ι f u w+readWedge ι f v w) ∧
    (∀ u v w, readWedge ι f u (v+w)=readWedge ι f u v+readWedge ι f u w) ∧
    (∀ u v, readWedge ι f u v=readWedge ι f v u) ∧
    (∀ u, readWedge ι f u u=0) := by
  have hb (u v : V) : bit (readWedge ι f u v) := by
    have h : ∀ c : ZMod 2, c=0 ∨ c=1 := by decide
    unfold readWedge
    rcases h (f (wedgePair u v)) with he | he
    · exact Or.inl ((congrArg ι he).trans (map_zero ι))
    · exact Or.inr ((congrArg ι he).trans (map_one ι))
  have hL (u v w : V) :
      readWedge ι f (u+v) w=readWedge ι f u w+readWedge ι f v w := by
    have he (x : V) : Function.update ![u,w] (0 : Fin 2) x= ![x,w] := by
      funext i
      fin_cases i <;> simp
    have hx := (exteriorPower.ιMulti (ZMod 2) 2).map_update_add ![u,w] 0 u v
    rw [he,he,he] at hx
    unfold readWedge wedgePair
    rw [hx,map_add,map_add]
  have hR (u v w : V) :
      readWedge ι f u (v+w)=readWedge ι f u v+readWedge ι f u w := by
    have he (x : V) : Function.update ![u,v] (1 : Fin 2) x= ![u,x] := by
      funext i
      fin_cases i <;> simp
    have hx := (exteriorPower.ιMulti (ZMod 2) 2).map_update_add ![u,v] 1 v w
    rw [he,he,he] at hx
    unfold readWedge wedgePair
    rw [hx,map_add,map_add]
  have ha (u : V) : readWedge ι f u u=0 := by
    have he : wedgePair u u=0 :=
      (exteriorPower.ιMulti (ZMod 2) 2).map_eq_zero_of_eq ![u,u]
        (i:=0) (j:=1) rfl (by decide)
    unfold readWedge
    rw [he,map_zero,map_zero]
  refine ⟨hb,hL,hR,?_,ha⟩
  intro u v
  have hx := ha (u+v)
  rw [hL,hR,hR,ha,ha,zero_add,add_zero] at hx
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  linear_combination hx-readWedge ι f v u*h2

theorem readWedge_exists (ι : ZMod 2 →+* K) (A : V → V → K)
    (hb : ∀ u v, bit (A u v))
    (hl : ∀ u v w, A (u+v) w=A u w+A v w)
    (hr : ∀ u v w, A u (v+w)=A u v+A u w)
    (ha : ∀ u, A u u=0) :
    ∃ f : Module.Dual (ZMod 2) (ExteriorAlgebra.exteriorPower (ZMod 2) 2 V), readWedge ι f=A := by
  classical
  have hex (u v : V) : ∃ x : ZMod 2, ι x=A u v := by
    rcases hb u v with h | h
    · exact ⟨0,(map_zero ι).trans h.symm⟩
    · exact ⟨1,(map_one ι).trans h.symm⟩
  choose B hB using hex
  have hL (u v w : V) : B (u+v) w=B u w+B v w := by
    apply ι.injective
    rw [map_add,hB,hB,hB,hl]
  have hR (u v w : V) : B u (v+w)=B u v+B u w := by
    apply ι.injective
    rw [map_add,hB,hB,hB,hr]
  let g (m : Fin 2 → V) := B (m 0) (m 1)
  have hadd (m : Fin 2 → V) (i : Fin 2) (x y : V) :
      g (Function.update m i (x+y))=g (Function.update m i x)+g (Function.update m i y) := by
    fin_cases i
    · simpa [g] using hL x y (m 1)
    · simpa [g] using hR (m 0) x y
  have hsmul (m : Fin 2 → V) (i : Fin 2) (c : ZMod 2) (x : V) :
      g (Function.update m i (c • x))=c • g (Function.update m i x) := by
    have h : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
    rcases h c with rfl | rfl
    · rw [zero_smul,zero_smul]
      have he := hadd m i 0 0
      rw [add_zero] at he
      exact add_left_cancel (he.symm.trans (add_zero _).symm)
    · rw [one_smul,one_smul]
  have halt (m : Fin 2 → V) (i j : Fin 2) (h : m i=m j) (hne : i≠j) : g m=0 := by
    have he : m 0=m 1 := by
      fin_cases i <;> fin_cases j
      · exact (hne rfl).elim
      · exact h
      · exact h.symm
      · exact (hne rfl).elim
    apply ι.injective
    unfold g
    rw [he,hB,ha,map_zero]
  let G : AlternatingMap (ZMod 2) V (ZMod 2) (Fin 2) :=
    { toMultilinearMap := MultilinearMap.mk' g hadd hsmul
      map_eq_zero_of_eq' := halt }
  refine ⟨exteriorPower.alternatingMapLinearEquiv G,?_⟩
  funext u v
  unfold readWedge wedgePair
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact hB u v

end Wedges

-- Pull the dual annihilator back along (u,v) ↦ u ∧ v. The bit in K
-- is the image of its binary coefficient under the prime-field embedding.
theorem saturatedWedge_annihilator_card_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    [Module (ZMod 2) (K × traceDual n k)] :
    Nat.card (wedgeSpan (saturatedPair n k)).dualAnnihilator=2^(2*n) := by
  let ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  let U := wedgeSpan (saturatedPair n k)
  have hmem (f : U.dualAnnihilator) : readWedge ι f.val ∈ saturatedPolars n k := by
    obtain ⟨hb,hl,hr,hs,ha⟩ := readWedge_properties ι f.val
    refine ⟨hb,hl,hr,hs,ha,?_⟩
    intro u v h
    have hz := (wedgeSpan_annihilator_iff (saturatedPair n k) f.val).mp f.property u v h
    unfold readWedge
    rw [hz,map_zero]
  let F : U.dualAnnihilator → saturatedPolars n k :=
    fun f => ⟨readWedge ι f.val,hmem f⟩
  have hi : Function.Injective F := by
    intro f g h
    apply Subtype.ext
    apply readWedge_injective ι
    exact congrArg Subtype.val h
  have hs : Function.Surjective F := by
    rintro ⟨A,hA⟩
    rcases hA with ⟨hb,hl,hr,_,ha,hv⟩
    obtain ⟨f,hf⟩ := readWedge_exists ι A hb hl hr ha
    have hm : f ∈ U.dualAnnihilator := by
      apply (wedgeSpan_annihilator_iff (saturatedPair n k) f).mpr
      intro u v h
      apply ι.injective
      rw [map_zero]
      change readWedge ι f u v=0
      rw [hf]
      exact hv u v h
    exact ⟨⟨f,hm⟩,Subtype.ext hf⟩
  exact (Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩)).trans
    (saturatedPolars_card_fromPolars n hn hcard k hk hpol)

theorem saturatedWedge_annihilator_card [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    [Module (ZMod 2) (K × traceDual n k)] :
    Nat.card (wedgeSpan (saturatedPair n k)).dualAnnihilator=2^(2*n) := by
  exact saturatedWedge_annihilator_card_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk)

-- Keep the generic dimension argument independent of the concrete
-- exterior algebra and the choice of a trace-dual representation.
theorem binary_finrank_from_card (X : Type*) [AddCommGroup X] [Module (ZMod 2) X]
    (d : ℕ) (hc : Nat.card X=2^d) : Module.finrank (ZMod 2) X=d := by
  have hpos : Nat.card X ≠ 0 := by rw [hc]; exact pow_ne_zero _ (by decide)
  letI : Finite X := Nat.finite_of_card_ne_zero hpos
  letI : Fintype X := Fintype.ofFinite X
  have ht : Fintype.card X=Fintype.card (ZMod 2)^Module.finrank (ZMod 2) X :=
    Module.card_eq_pow_finrank
  rw [Nat.card_eq_fintype_card,ht,ZMod.card] at hc
  exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective hc

set_option maxHeartbeats 1200000 in
theorem binary_rank_of_annihilator_card {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] [Module.Finite (ZMod 2) W]
    (U : Submodule (ZMod 2) W) (d : ℕ)
    (hc : Nat.card U.dualAnnihilator=2^d) :
    Module.finrank (ZMod 2) U=Module.finrank (ZMod 2) W-d := by
  have ha : Module.finrank (ZMod 2) U.dualAnnihilator=d :=
    binary_finrank_from_card U.dualAnnihilator d hc
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [ha] at he
  omega

set_option maxHeartbeats 1200000 in
theorem saturatedWedge_rank_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) :
    letI := observationModule n k
    Module.finrank (ZMod 2) (wedgeSpan (saturatedPair n k)) =
      Nat.choose (2*n-1) 2 - 2*n := by
  letI := observationModule n k
  let U := wedgeSpan (saturatedPair n k)
  have hd : Module.finrank (ZMod 2) (K × traceDual n k)=2*n-1 := by
    have ht : Fintype.card (K × traceDual n k) =
        Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) (K × traceDual n k) :=
      Module.card_eq_pow_finrank
    rw [observationDomain_card n (by omega) hcard k hk,ZMod.card] at ht
    exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective ht.symm
  have hc : Nat.card U.dualAnnihilator=2^(2*n) :=
    saturatedWedge_annihilator_card_fromPolars n hn hcard k hk hpol
  have he := binary_rank_of_annihilator_card U (2*n) hc
  rw [exteriorPower.finrank_eq,hd] at he
  exact he

theorem saturatedWedge_rank [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    letI := observationModule n k
    Module.finrank (ZMod 2) (wedgeSpan (saturatedPair n k)) =
      Nat.choose (2*n-1) 2 - 2*n := by
  exact saturatedWedge_rank_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk)

-- Section 4. In characteristic two the difference of two candidates is
-- their sum. On saturated probes agreement of signs determines every
-- individual second difference, not only the aggregate.
theorem saturated_agreement_iff [Fintype K] (n : ℕ)
    (hcard : Fintype.card K=2^n) (k : K) (P : (K × traceDual n k) → K)
    (hb : ∀ z, bit (P z)) (u v : K × traceDual n k)
    (hs : saturatedPair n k u v) :
    signedCorrelation P u v=signedCorrelation (referenceLift n k) u v ↔
      ∀ z, secondDifference P u v z=secondDifference (referenceLift n k) u v z := by
  constructor
  · intro h z
    rcases hs with hp | hn
    · exact ((signedCorrelation_pos_iff P u v).mp (h.trans hp) z).trans
        ((signedCorrelation_pos_iff _ u v).mp hp z).symm
    · exact ((signedCorrelation_neg_iff P hb u v).mp (h.trans hn) z).trans
        ((signedCorrelation_neg_iff _ (referenceLift_bit n hcard k) u v).mp hn z).symm
  · intro he
    unfold signedCorrelation
    exact Finset.sum_congr rfl (fun z _ => congrArg bitSign (he z))

theorem secondDifference_split {V : Type*} [AddCommGroup V]
    (f : V → K) (u v w z : V) :
    secondDifference f (u+v) w z=
      secondDifference f u w z+secondDifference f v w (z+u) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  simp only [secondDifference,← add_assoc]
  linear_combination -(f (z+u+w)+f (z+u))*h2

theorem secondDifference_constant_iff {V : Type*} [AddCommGroup V] (f : V → K) :
    (∀ u v z, secondDifference f u v z=secondDifference f u v 0) ↔
    (∀ u v w, secondDifference f (u+v) w 0=
      secondDifference f u w 0+secondDifference f v w 0) := by
  constructor
  · intro h u v w
    rw [secondDifference_split,h v w (0+u)]
  · intro h u v z
    have he := h z u v
    rw [secondDifference_split,zero_add] at he
    exact add_left_cancel he

theorem saturatedOffset_mem_iff [Fintype K] (n : ℕ) (k : K)
    (f : (K × traceDual n k) → K) (hb : ∀ z, bit (f z)) :
    f ∈ saturatedOffsetGroup n k ↔
      (∀ u v z, secondDifference f u v z=secondDifference f u v 0) ∧
      (∀ u v, saturatedPair n k u v → secondDifference f u v 0=0) := by
  rw [secondDifference_constant_iff]
  constructor
  · rintro ⟨_,_,hl,_,_,_,hv⟩
    exact ⟨hl,hv⟩
  · rintro ⟨hl,hv⟩
    refine ⟨hb,fun u v => secondDifference_bit f hb u v 0,hl,?_,
      fun u v => secondDifference_swap f u v 0,?_,hv⟩
    · intro u v w
      change secondDifference f u (v+w) 0=secondDifference f u v 0+secondDifference f u w 0
      rw [secondDifference_swap f u (v+w),hl,secondDifference_swap f v u,
        secondDifference_swap f w u]
    · intro u
      have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
      have hu : u+u=0 := by
        letI := observationModule n k
        simpa only [two_smul] using ZModModule.char_nsmul_eq_zero 2 u
      change secondDifference f u u 0=0
      simp only [secondDifference,zero_add,hu]
      linear_combination (f u+f 0)*h2

theorem reference_zero_of_not_saturated [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (u v : K × traceDual n k) (h : ¬ saturatedPair n k u v) :
    signedCorrelation (referenceLift n k) u v=0 := by
  classical
  rcases u with ⟨a,c⟩
  rcases v with ⟨b,d⟩
  rw [saturatedPair_iff n (by omega) hcard k hk] at h
  rw [reference_correlation_formula n (by omega) hcard k hk]
  unfold referenceExpected
  rw [if_neg h]

theorem saturatedOffset_compatible [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (f : (K × traceDual n k) → K) (hf : f ∈ saturatedOffsetGroup n k) :
    sameSignature (fun z => referenceLift n k z+f z) (referenceLift n k) := by
  intro u v
  have hb : ∀ z, bit (f z) := hf.1
  obtain ⟨hc,hv⟩ := (saturatedOffset_mem_iff n k f hb).mp hf
  rw [signedCorrelation_const_shift _ _ (referenceLift_bit n hcard k) u v _
    (secondDifference_bit f hb u v 0) (hc u v)]
  by_cases hs : saturatedPair n k u v
  · rw [hv u v hs]
    simp [bitSign]
  · rw [reference_zero_of_not_saturated n hn hcard k hk u v hs,mul_zero]

-- Conditional converse: once the discrepancy has constant second
-- differences, matching saturated signs already forces full agreement.
theorem signature_iff_saturated_of_quadratic_offset [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (hq : ∀ u v z, secondDifference (fun x => referenceLift n k x+P x) u v z=
      secondDifference (fun x => referenceLift n k x+P x) u v 0) :
    sameSignature P (referenceLift n k) ↔
      (∀ u v, saturatedPair n k u v →
        signedCorrelation P u v=signedCorrelation (referenceLift n k) u v) := by
  constructor
  · exact fun h u v _ => h u v
  · intro h
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    let f := fun z => referenceLift n k z+P z
    have hf (z) : bit (f z) := bit_add _ _ (referenceLift_bit n hcard k z) (hb z)
    have hm : f ∈ saturatedOffsetGroup n k := by
      refine (saturatedOffset_mem_iff n k f hf).mpr ⟨hq,?_⟩
      intro u v hs
      have he := (saturated_agreement_iff n hcard k P hb u v hs).mp (h u v hs) 0
      unfold f
      rw [secondDifference_add,he]
      linear_combination secondDifference (referenceLift n k) u v 0*h2
    have he : (fun z => referenceLift n k z+f z)=P := by
      funext z
      unfold f
      linear_combination referenceLift n k z*h2
    have hh := saturatedOffset_compatible n hn hcard k hk f hm
    rwa [he] at hh

-- A fixed second input of one suffices for a balanced reference probe.
theorem reference_zero_probe [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    ∃ a : K, signedCorrelation (referenceLift n k) (a,0) (1,0)=0 := by
  have he : ∃ a : K, ¬ (cubeB a 1=0 ∨ cubeB a 1=k) := by
    by_contra h
    apply (one_ne_zero : (1:K)≠0)
    apply translation_parameter_injective n hn hcard k
    intro a
    have ha : cubeB a 1=0 ∨ cubeB a 1=k := by
      by_contra hh
      exact h ⟨a,hh⟩
    rw [(artinSchreier_kernel k _).mpr ha]
    exact ((artinSchreier_kernel k (cubeB a 0)).mpr (Or.inl (by simp [cubeB]))).symm
  obtain ⟨a,ha⟩ := he
  exact ⟨a,reference_nonsingular_zero n (by omega) hcard k hk a 1 0 0
    (fun h => ha (Or.inl h)) (fun h => ha (Or.inr h))⟩

theorem constant_second_nonzero {V : Type*} [AddCommGroup V] [Fintype V]
    (P : V → K) (u v : V)
    (h : ∀ z, secondDifference P u v z=secondDifference P u v 0) :
    signedCorrelation P u v≠0 := by
  classical
  have he : signedCorrelation P u v=
      ∑ _z : V, bitSign (secondDifference P u v 0) :=
    Finset.sum_congr rfl (fun z _ => congrArg bitSign (h z))
  rw [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply mul_ne_zero
  · exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V).ne'
  · unfold bitSign
    split <;> norm_num

theorem quadratic_candidate_excluded [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (P : (K × traceDual n k) → K)
    (hq : ∀ u v z, secondDifference P u v z=secondDifference P u v 0) :
    ¬ sameSignature P (referenceLift n k) := by
  intro h
  obtain ⟨a,ha⟩ := reference_zero_probe n hn hcard k hk
  exact constant_second_nonzero P (a,0) (1,0) (hq _ _) ((h _ _).trans ha)

def firstDifference {V : Type*} [AddCommGroup V] (P : V → K) (a z : V) : K :=
  P (z+a)+P z

theorem second_first_commute {V : Type*} [AddCommGroup V] (P : V → K) (a u v z : V) :
    secondDifference (firstDifference P a) u v z=
      secondDifference P u v (z+a)+secondDifference P u v z := by
  unfold secondDifference firstDifference
  rw [show z+u+v+a=z+a+u+v by abel,show z+u+a=z+a+u by abel,
    show z+v+a=z+a+v by abel]
  ring

theorem saturated_first_vanish [Fintype K] (n : ℕ) (k : K)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (a u v : K × traceDual n k) (hs : saturatedPair n k u v)
    (he : signedCorrelation P u v=signedCorrelation (referenceLift n k) u v)
    (z : K × traceDual n k) :
    secondDifference (firstDifference P a) u v z=0 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  rw [second_first_commute]
  rcases hs with hp | hn
  · have h := (signedCorrelation_pos_iff P u v).mp (he.trans hp)
    rw [h,h,add_zero]
  · have h := (signedCorrelation_neg_iff P hb u v).mp (he.trans hn)
    rw [h,h]
    linear_combination h2

theorem cubic_contraction_mem [Fintype K] (n : ℕ) (k : K)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (he : ∀ u v, saturatedPair n k u v →
      signedCorrelation P u v=signedCorrelation (referenceLift n k) u v)
    (a : K × traceDual n k)
    (hc : ∀ u v z, secondDifference (firstDifference P a) u v z=
      secondDifference (firstDifference P a) u v 0) :
    firstDifference P a ∈ saturatedOffsetGroup n k := by
  have hf (z) : bit (firstDifference P a z) := bit_add _ _ (hb (z+a)) (hb z)
  refine (saturatedOffset_mem_iff n k _ hf).mpr ⟨hc,?_⟩
  exact fun u v hs => saturated_first_vanish n k P hb a u v hs (he u v hs) 0

theorem quadratic_wedge_representation {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (ι : ZMod 2 →+* K) (f : V → K) (hb : ∀ z, bit (f z))
    (hq : ∀ u v z, secondDifference f u v z=secondDifference f u v 0) :
    ∃ g : Module.Dual (ZMod 2) (ExteriorAlgebra.exteriorPower (ZMod 2) 2 V),
      readWedge ι g=fun u v => secondDifference f u v 0 := by
  let A (u v : V) := secondDifference f u v 0
  have hL := (secondDifference_constant_iff f).mp hq
  have hR (u v w : V) : A u (v+w)=A u v+A u w := by
    unfold A
    rw [secondDifference_swap f u (v+w),hL,secondDifference_swap f v u,
      secondDifference_swap f w u]
  have ha (u : V) : A u u=0 := by
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    have hu : u+u=0 := by
      simpa only [two_smul] using ZModModule.char_nsmul_eq_zero 2 u
    simp only [A,secondDifference,zero_add,hu]
    linear_combination (f u+f 0)*h2
  exact readWedge_exists ι A (fun u v => secondDifference_bit f hb u v 0) hL hR ha

-- Only a generating set of wedges is needed to test a quadratic offset.
theorem quadratic_vanish_span {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (S T : V → V → Prop) (hspan : wedgeSpan T ≤ wedgeSpan S)
    (f : V → K) (hb : ∀ z, bit (f z))
    (hq : ∀ u v z, secondDifference f u v z=secondDifference f u v 0)
    (hs : ∀ u v, S u v → secondDifference f u v 0=0) :
    ∀ u v, T u v → secondDifference f u v 0=0 := by
  let A (u v : V) := secondDifference f u v 0
  let ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  obtain ⟨g,hg⟩ := quadratic_wedge_representation ι f hb hq
  change readWedge ι g=A at hg
  have hm : g ∈ (wedgeSpan S).dualAnnihilator := by
    apply (wedgeSpan_annihilator_iff S g).mpr
    intro u v h
    apply ι.injective
    rw [map_zero]
    change readWedge ι g u v=0
    rw [hg]
    exact hs u v h
  have ht : g ∈ (wedgeSpan T).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator] at hm ⊢
    exact fun z hz => hm z (hspan hz)
  intro u v h
  change A u v=0
  rw [← hg]
  unfold readWedge
  rw [(wedgeSpan_annihilator_iff T g).mp ht u v h,map_zero]

theorem cubic_contraction_of_spanning [Fintype K] (n : ℕ) (k : K)
    (S : (K × traceDual n k) → (K × traceDual n k) → Prop)
    (hs : ∀ u v, S u v → saturatedPair n k u v)
    (hspan : letI := observationModule n k; wedgeSpan (saturatedPair n k) ≤ wedgeSpan S)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (he : ∀ u v, S u v →
      signedCorrelation P u v=signedCorrelation (referenceLift n k) u v)
    (a : K × traceDual n k)
    (hc : ∀ u v z, secondDifference (firstDifference P a) u v z=
      secondDifference (firstDifference P a) u v 0) :
    firstDifference P a ∈ saturatedOffsetGroup n k := by
  letI := observationModule n k
  have hf (z) : bit (firstDifference P a z) := bit_add _ _ (hb (z+a)) (hb z)
  refine (saturatedOffset_mem_iff n k _ hf).mpr ⟨hc,?_⟩
  apply quadratic_vanish_span S (saturatedPair n k) hspan _ hf hc
  exact fun u v h => saturated_first_vanish n k P hb a u v (hs u v h) (he u v h) 0

-- Section 4, mixed contractions. The mixed parameter is unique for each
-- slice, so additivity of the slices forces additivity of the parameter.
theorem mixed_contraction_parameter_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    (S : (K × traceDual n k) → (K × traceDual n k) → (K × traceDual n k) → K)
    (hp : ∀ z, S z ∈ saturatedPolars n k)
    (hl : ∀ u v x y, S (u+v) x y=S u x y+S v x y)
    (ha : ∀ u y, S u u y=0) :
    ∃ T : K →+ K, (∀ x a (y : traceDual n k),
      S (x,0) (a,0) (0,y)=traceF n ((y:K)*cubeB a (T x))) ∧
      (∀ x, cubeB x (T x)=0 ∨ cubeB x (T x)=k) := by
  have h (x : K) : ∃! t : K, ∀ a (y : traceDual n k),
      S (x,0) (a,0) (0,y)=traceF n ((y:K)*cubeB a t) := by
    have hm := hp (x,0)
    rw [hpol] at hm
    obtain ⟨p,hp'⟩ := hm
    have ht (a : K) (y : traceDual n k) :
        S (x,0) (a,0) (0,y)=traceF n ((y:K)*cubeB a p.2.2) := by
      rw [← hp']
      have hz : traceF n (0:K)=0 := by simp [traceF]
      simp [explicitPolar,cubeB,hz]
    refine ⟨p.2.2,ht,?_⟩
    intro t h
    apply translation_parameter_injective n hn hcard k t p.2.2
    intro a
    apply (traceDual_rep_eq_iff n (by omega) hcard k _ _ hk).mp
    intro y
    exact (h a y).symm.trans (ht a y)
  choose t ht using fun x => (h x).exists
  have hadd (x z : K) : t (x+z)=t x+t z := by
    apply (h (x+z)).unique (ht (x+z))
    intro a y
    have he := hl (x,0) (z,0) (a,0) (0,y)
    rw [cubeB_add_right,mul_add,traceF_add (CharP.cast_eq_zero K 2),← ht,← ht]
    simpa using he
  let T : K →+ K :=
    { toFun := t
      map_add' := hadd
      map_zero' := by
        have he := hadd 0 0
        rw [add_zero] at he
        exact add_left_cancel (he.symm.trans (add_zero _).symm) }
  refine ⟨T,ht,?_⟩
  intro x
  apply (traceDual_annihilator n (by omega) hcard k _ hk).mp
  intro y
  exact (ht x x y).symm.trans (ha (x,0) (0,y))

theorem mixed_contraction_parameter [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (S : (K × traceDual n k) → (K × traceDual n k) → (K × traceDual n k) → K)
    (hp : ∀ z, S z ∈ saturatedPolars n k)
    (hl : ∀ u v x y, S (u+v) x y=S u x y+S v x y)
    (ha : ∀ u y, S u u y=0) :
    ∃ T : K →+ K, (∀ x a (y : traceDual n k),
      S (x,0) (a,0) (0,y)=traceF n ((y:K)*cubeB a (T x))) ∧
      (∀ x, cubeB x (T x)=0 ∨ cubeB x (T x)=k) := by
  exact mixed_contraction_parameter_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) S hp hl ha

theorem cubeB_zero_right (a x : K) (ha : a≠0) (h : cubeB a x=0) :
    x=0 ∨ x=a := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl ((mul_eq_zero.mp h).resolve_left ha)
  · right
    linear_combination h-a*h2

theorem four_point_bound (a b c d : K) :
    ({a,b,c,d} : Set K).ncard ≤ 4 := by
  have h1 := Set.ncard_insert_le a ({b,c,d} : Set K)
  have h2 := Set.ncard_insert_le b ({c,d} : Set K)
  have h3 := Set.ncard_insert_le c ({d} : Set K)
  rw [Set.ncard_singleton] at h3
  omega

theorem cubeB_line_bound [Fintype K] (a k : K) (ha : a≠0)
    (D : Set K) (hD : ∀ x ∈ D, cubeB a x=0 ∨ cubeB a x=k) :
    D.ncard ≤ 4 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  obtain ⟨b,hb⟩ : ∃ b : K, ∀ x : K, cubeB a x=k → cubeB a b=k := by
    by_cases h : ∃ x : K, cubeB a x=k
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ _ => hx⟩
    · exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩
  apply le_trans _ (four_point_bound 0 a b (a+b))
  refine Set.ncard_le_ncard ?_
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rcases hD x hx with h | h
  · rcases cubeB_zero_right a x ha h with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
  · have hz : cubeB a (x+b)=0 := by
      rw [cubeB_add_right,h,hb x h]
      linear_combination k*h2
    right
    right
    rcases cubeB_zero_right a (x+b) ha hz with h0 | h1
    · left
      linear_combination h0-b*h2
    · right
      linear_combination h1-b*h2

-- A nonzero kernel vector bounds the image. A nonzero image vector
-- bounds the kernel by the same argument, contradicting |K| > 16.
theorem mixed_kernel_forces_zero [Fintype K] (hsize : 16 < Nat.card K)
    (k : K) (T : K →+ K) (ht : ∀ x, cubeB x (T x)=0 ∨ cubeB x (T x)=k)
    (a : K) (ha : a≠0) (hta : T a=0) : ∀ x, T x=0 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hf (u v : K) (hu : T u=0) : cubeB u (T v)=0 ∨ cubeB u (T v)=k := by
    have he := ht (u+v)
    have hl : cubeB (u+v) (T v)=cubeB u (T v)+cubeB v (T v) := by
      unfold cubeB
      linear_combination u*v*T v*h2
    rw [map_add,hu,zero_add,hl] at he
    rcases ht v with h | h
    · rwa [h,add_zero] at he
    · rw [h] at he
      rcases he with he | he
      · right
        linear_combination he-k*h2
      · left
        linear_combination he
  intro b
  by_contra htb
  have hr : Nat.card T.range ≤ 4 := by
    change (T.range : Set K).ncard ≤ 4
    apply cubeB_line_bound a k ha
    rintro _ ⟨x,rfl⟩
    exact hf a x hta
  have hk : Nat.card T.ker ≤ 4 := by
    change (T.ker : Set K).ncard ≤ 4
    apply cubeB_line_bound (T b) k htb
    intro x hx
    have he : cubeB (T b) x=cubeB x (T b) := by unfold cubeB; ring
    rw [he]
    exact hf x b hx
  have hq : Nat.card (K ⧸ T.ker)=Nat.card T.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange T).toEquiv
  apply (not_le.mpr hsize)
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup T.ker,hq]
  exact Nat.mul_le_mul hr hk

theorem mixed_has_zero [Fintype K] (hsize : 16 < Nat.card K)
    (k : K) (hk : k≠0) (T : K →+ K)
    (ht : ∀ x, cubeB x (T x)=0 ∨ cubeB x (T x)=k) :
    ∃ a : K, a≠0 ∧ cubeB a (T a)=0 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have outside (x : K) : ∃ y : K, y≠0 ∧ y≠1 ∧ y≠x ∧ y≠1+x := by
    by_contra h
    have hs : (Set.univ : Set K) ⊆ {0,1,x,1+x} := by
      intro y _
      by_contra hy
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hy
      exact h ⟨y,hy⟩
    have hc := (Set.ncard_le_ncard hs).trans (four_point_bound 0 1 x (1+x))
    rw [Set.ncard_univ] at hc
    omega
  obtain ⟨x,hx,hx1,_,_⟩ := outside 0
  obtain ⟨y,hy,hy1,hyx,hyx1⟩ := outside x
  by_contra h
  have hall (v : K) (hv : v≠0) : cubeB v (T v)=k :=
    (ht v).resolve_left (fun hz => h ⟨v,hv,hz⟩)
  have mixed (v : K) (hv : v≠0) (hv1 : v≠1) :
      cubeB 1 (T v)+cubeB v (T 1)=k := by
    have hn : 1+v≠0 := by
      intro he
      apply hv1
      linear_combination he-h2
    have he := hall (1+v) hn
    rw [map_add,cubeB_add_right] at he
    have hl (z : K) : cubeB (1+v) z=cubeB 1 z+cubeB v z := by
      unfold cubeB
      linear_combination v*z*h2
    rw [hl,hl,hall 1 one_ne_zero,hall v hv] at he
    linear_combination he-k*h2
  have hxy : x+y≠0 := by
    intro he
    apply hyx
    linear_combination he-x*h2
  have hxy1 : x+y≠1 := by
    intro he
    apply hyx1
    linear_combination he-x*h2
  have he := mixed (x+y) hxy hxy1
  have hl : cubeB (x+y) (T 1)=cubeB x (T 1)+cubeB y (T 1) := by
    unfold cubeB
    linear_combination x*y*T 1*h2
  rw [map_add,cubeB_add_right,hl] at he
  apply hk
  linear_combination he-mixed x hx hx1-mixed y hy hy1

theorem mixed_parameter_dichotomy [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) (T : K →+ K)
    (ht : ∀ x, cubeB x (T x)=0 ∨ cubeB x (T x)=k) :
    (∀ x, T x=0) ∨ (∀ x, T x=x) := by
  have hsize : 16 < Nat.card K := by
    rw [Nat.card_eq_fintype_card,hcard]
    exact lt_of_lt_of_le (by decide : 16 < (2:ℕ)^7)
      (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨a,ha,hz⟩ := mixed_has_zero hsize k hk T ht
  rcases cubeB_zero_right a (T a) ha hz with h | h
  · exact Or.inl (mixed_kernel_forces_zero hsize k T ht a ha h)
  right
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  let D : K →+ K := T+AddMonoidHom.id K
  have hd (x : K) : cubeB x (D x)=0 ∨ cubeB x (D x)=k := by
    change cubeB x (T x+x)=0 ∨ cubeB x (T x+x)=k
    have he : cubeB x x=0 := by unfold cubeB; linear_combination x^3*h2
    rw [cubeB_add_right,he,add_zero]
    exact ht x
  have hda : D a=0 := by
    change T a+a=0
    rw [h]
    linear_combination a*h2
  intro x
  have he : T x+x=0 := mixed_kernel_forces_zero hsize k D hd a ha hda x
  linear_combination he-x*h2

-- This is the mixed block of Section 4. No condition on the pure-x
-- block other than the stated contraction hypotheses is used here.
theorem cubic_mixed_block_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    (S : (K × traceDual n k) → (K × traceDual n k) → (K × traceDual n k) → K)
    (hp : ∀ z, S z ∈ saturatedPolars n k)
    (hl : ∀ u v x y, S (u+v) x y=S u x y+S v x y)
    (ha : ∀ u y, S u u y=0) :
    (∀ z (c d : traceDual n k), S z (0,c) (0,d)=0) ∧
    ((∀ x a (y : traceDual n k), S (x,0) (a,0) (0,y)=0) ∨
     (∀ x a (y : traceDual n k), S (x,0) (a,0) (0,y)=traceF n ((y:K)*cubeB a x))) := by
  constructor
  · intro z c d
    obtain ⟨_,_,_,_,_,hv⟩ := hp z
    exact hv _ _ (saturated_pure_y n hcard k c d)
  · obtain ⟨T,hT,ht⟩ := mixed_contraction_parameter_fromPolars n hn hcard k hk hpol S hp hl ha
    rcases mixed_parameter_dichotomy n hn hcard k hk T ht with hz | hi
    · left
      intro x a y
      rw [hT,hz]
      simp [cubeB,traceF]
    · right
      intro x a y
      rw [hT,hi]

theorem cubic_mixed_block [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (S : (K × traceDual n k) → (K × traceDual n k) → (K × traceDual n k) → K)
    (hp : ∀ z, S z ∈ saturatedPolars n k)
    (hl : ∀ u v x y, S (u+v) x y=S u x y+S v x y)
    (ha : ∀ u y, S u u y=0) :
    (∀ z (c d : traceDual n k), S z (0,c) (0,d)=0) ∧
    ((∀ x a (y : traceDual n k), S (x,0) (a,0) (0,y)=0) ∨
     (∀ x a (y : traceDual n k), S (x,0) (a,0) (0,y)=traceF n ((y:K)*cubeB a x))) := by
  exact cubic_mixed_block_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) S hp hl ha

-- Pull back the pure block to Paper 001's audited trace rigidity lemma.
theorem cubic_pure_block_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    (S : (K × traceDual n k) → (K × traceDual n k) → (K × traceDual n k) → K)
    (hp : ∀ z, S z ∈ saturatedPolars n k)
    (hl : ∀ u v x y, S (u+v) x y=S u x y+S v x y)
    (h12 : ∀ u v w, S u v w=S v u w)
    (ha : ∀ u y, S u u y=0) :
    ∀ a b c : K, S (a,0) (b,0) (c,0)=0 := by
  let F (a b c : K) := S (a,0) (b,0) (c,0)
  have h23 (a b c : K) : F a b c=F a c b := by
    obtain ⟨_,_,_,hs,_,_⟩ := hp (a,0)
    exact hs (b,0) (c,0)
  have hadd (a b c d : K) : F (a+b) c d=F a c d+F b c d := by
    simpa [F] using hl (a,0) (b,0) (c,0) (d,0)
  apply CoefficientBridge.cubic_trace_rigidity n hn hcard k hk F
    (fun a b c => h12 (a,0) (b,0) (c,0)) h23 (fun a b => ha (a,0) (b,0)) hadd
  intro a
  have hm := hp (a,0)
  rw [hpol] at hm
  obtain ⟨p,hp'⟩ := hm
  refine ⟨(p.1:K),if p.2.1 then 1 else 0,?_⟩
  intro b c
  have he : cubeB b c=b^2*c+b*c^2 := by unfold cubeB; ring
  have hz : traceF n (0:K)=0 := by simp [traceF]
  unfold F
  rw [← hp']
  simp [explicitPolar,he,hz]

theorem cubic_pure_block [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (S : (K × traceDual n k) → (K × traceDual n k) → (K × traceDual n k) → K)
    (hp : ∀ z, S z ∈ saturatedPolars n k)
    (hl : ∀ u v x y, S (u+v) x y=S u x y+S v x y)
    (h12 : ∀ u v w, S u v w=S v u w)
    (ha : ∀ u y, S u u y=0) :
    ∀ a b c : K, S (a,0) (b,0) (c,0)=0 := by
  exact cubic_pure_block_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) S hp hl h12 ha

def thirdAtZero {V : Type*} [AddCommGroup V] (P : V → K) (u v w : V) : K :=
  secondDifference (firstDifference P u) v w 0

theorem reference_third (n : ℕ) (k a b x : K) (c d y : traceDual n k) :
    thirdAtZero (referenceLift n k) (a,c) (b,d) (x,y)=
      traceF n ((y:K)*cubeB b a)+traceF n ((d:K)*cubeB x a)+
      traceF n ((c:K)*cubeB x b) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  unfold thirdAtZero
  rw [second_first_commute,zero_add]
  change secondDifference (referenceLift n k) (b,d) (x,y) (a,c)+
    secondDifference (referenceLift n k) (b,d) (x,y) (0,0)=_
  rw [reference_second_expansion,reference_second_expansion]
  rw [← traceF_add h2,← traceF_add h2,← traceF_add h2]
  apply congrArg (traceF n)
  have hz : ((0 : traceDual n k):K)=0 := rfl
  simp only [hz,zero_add,zero_mul,cubeB]
  have hd := cube_polar h2 b a x
  have hy := cube_polar h2 x a b
  linear_combination (d:K)*hd+(y:K)*hy

theorem cubic_tensor_rigidity_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    (S : (K × traceDual n k) → (K × traceDual n k) → (K × traceDual n k) → K)
    (hp : ∀ z, S z ∈ saturatedPolars n k)
    (hl : ∀ u v x y, S (u+v) x y=S u x y+S v x y)
    (h12 : ∀ u v w, S u v w=S v u w)
    (ha : ∀ u y, S u u y=0) :
    S=0 ∨ S=thirdAtZero (referenceLift n k) := by
  have hxxx := cubic_pure_block_fromPolars n hn hcard k hk hpol S hp hl h12 ha
  obtain ⟨hyy,hm⟩ := cubic_mixed_block_fromPolars n hn hcard k hk hpol S hp hl ha
  have h23 (u v w) : S u v w=S u w v := by
    obtain ⟨_,_,_,hs,_,_⟩ := hp u
    exact hs v w
  have hL (u v w z) : S u (v+w) z=S u v z+S u w z := by
    obtain ⟨_,h,_,_,_,_⟩ := hp u
    exact h v w z
  have hR (u v w z) : S u v (w+z)=S u v w+S u v z := by
    obtain ⟨_,_,h,_,_,_⟩ := hp u
    exact h v w z
  have hsplit (a b x : K) (c d y : traceDual n k) :
      S (a,c) (b,d) (x,y)=S (a,0) (b,0) (0,y)+S (a,0) (x,0) (0,d)+
        S (b,0) (x,0) (0,c) := by
    have h0 (v : K) (t : traceDual n k) : (v,t)=(v,0)+(0,t) := by simp
    conv_lhs => rw [h0 a c,h0 b d,h0 x y]
    simp only [hl,hL,hR,hxxx,hyy]
    rw [h23 (a,0) (0,d) (x,0),h12 (0,c) (b,0) (x,0),h23 (b,0) (0,c) (x,0),
        h12 (0,c) (b,0) (0,y),hyy,h23 (0,c) (0,d) (x,0),h12 (0,c) (x,0) (0,d),hyy]
    <;> simp only [zero_add,add_zero]
  rcases hm with hz | href
  · left
    funext u v w
    rcases u with ⟨a,c⟩
    rcases v with ⟨b,d⟩
    rcases w with ⟨x,y⟩
    change S (a,c) (b,d) (x,y)=0
    rw [hsplit,hz,hz,hz,zero_add,zero_add]
  · right
    funext u v w
    rcases u with ⟨a,c⟩
    rcases v with ⟨b,d⟩
    rcases w with ⟨x,y⟩
    rw [hsplit,href,href,href,reference_third]

theorem cubic_tensor_rigidity [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (S : (K × traceDual n k) → (K × traceDual n k) → (K × traceDual n k) → K)
    (hp : ∀ z, S z ∈ saturatedPolars n k)
    (hl : ∀ u v x y, S (u+v) x y=S u x y+S v x y)
    (h12 : ∀ u v w, S u v w=S v u w)
    (ha : ∀ u y, S u u y=0) :
    S=0 ∨ S=thirdAtZero (referenceLift n k) := by
  exact cubic_tensor_rigidity_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) S hp hl h12 ha

theorem thirdAtZero_swap {V : Type*} [AddCommGroup V] (P : V → K) (u v w : V) :
    thirdAtZero P u v w=thirdAtZero P v u w := by
  simp only [thirdAtZero,secondDifference,firstDifference,zero_add]
  rw [show v+w+u=u+w+v by abel,show v+u=u+v by abel,
      show w+u=u+w by abel,show w+v=v+w by abel]
  ring

theorem thirdAtZero_of_spanning_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    (S : (K × traceDual n k) → (K × traceDual n k) → Prop)
    (hs : ∀ u v, S u v → saturatedPair n k u v)
    (hspan : letI := observationModule n k; wedgeSpan (saturatedPair n k) ≤ wedgeSpan S)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (he : ∀ u v, S u v →
      signedCorrelation P u v=signedCorrelation (referenceLift n k) u v)
    (hc : ∀ a u v z, secondDifference (firstDifference P a) u v z=
      secondDifference (firstDifference P a) u v 0) :
    thirdAtZero P=0 ∨ thirdAtZero P=thirdAtZero (referenceLift n k) := by
  have hp (a) : thirdAtZero P a ∈ saturatedPolars n k := by
    have h := cubic_contraction_of_spanning n k S hs hspan P hb he a (hc a)
    obtain ⟨_,hh⟩ := h
    exact hh
  refine cubic_tensor_rigidity_fromPolars n hn hcard k hk hpol _ hp ?_ (thirdAtZero_swap P) ?_
  · intro u v x y
    obtain ⟨_,hL,_,_,_,_⟩ := hp x
    rw [thirdAtZero_swap P (u+v) x,hL,thirdAtZero_swap P x u,thirdAtZero_swap P x v]
  · intro u y
    obtain ⟨_,_,_,hsy,_,_⟩ := hp u
    obtain ⟨_,_,_,_,halt,_⟩ := hp y
    rw [hsy u y,thirdAtZero_swap P u y]
    exact halt u

theorem thirdAtZero_of_spanning [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (S : (K × traceDual n k) → (K × traceDual n k) → Prop)
    (hs : ∀ u v, S u v → saturatedPair n k u v)
    (hspan : letI := observationModule n k; wedgeSpan (saturatedPair n k) ≤ wedgeSpan S)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (he : ∀ u v, S u v →
      signedCorrelation P u v=signedCorrelation (referenceLift n k) u v)
    (hc : ∀ a u v z, secondDifference (firstDifference P a) u v z=
      secondDifference (firstDifference P a) u v 0) :
    thirdAtZero P=0 ∨ thirdAtZero P=thirdAtZero (referenceLift n k) := by
  exact thirdAtZero_of_spanning_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) S hs hspan P hb he hc

theorem thirdAtZero_eq_zero_iff {V : Type*} [AddCommGroup V] (P : V → K) :
    thirdAtZero P=0 ↔ ∀ u v z, secondDifference P u v z=secondDifference P u v 0 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  constructor
  · intro h u v z
    have he : thirdAtZero P z u v=0 := by rw [h] <;> rfl
    unfold thirdAtZero at he
    rw [second_first_commute,zero_add] at he
    linear_combination he-secondDifference P u v 0*h2
  · intro h
    funext z u v
    change thirdAtZero P z u v=0
    unfold thirdAtZero
    rw [second_first_commute,zero_add,h u v z]
    linear_combination secondDifference P u v 0*h2

theorem thirdAtZero_add {V : Type*} [AddCommGroup V] (P Q : V → K) (u v w : V) :
    thirdAtZero (fun z => P z+Q z) u v w=thirdAtZero P u v w+thirdAtZero Q u v w := by
  unfold thirdAtZero secondDifference firstDifference
  ring

theorem signature_of_matching_third [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (S : (K × traceDual n k) → (K × traceDual n k) → Prop)
    (hs : ∀ u v, S u v → saturatedPair n k u v)
    (hspan : letI := observationModule n k; wedgeSpan (saturatedPair n k) ≤ wedgeSpan S)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (he : ∀ u v, S u v →
      signedCorrelation P u v=signedCorrelation (referenceLift n k) u v)
    (h : thirdAtZero P=thirdAtZero (referenceLift n k)) :
    (fun z => referenceLift n k z+P z) ∈ saturatedOffsetGroup n k ∧
      sameSignature P (referenceLift n k) := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  let f := fun z => referenceLift n k z+P z
  have hf (z) : bit (f z) := bit_add _ _ (referenceLift_bit n hcard k z) (hb z)
  have hq : thirdAtZero f=0 := by
    funext u v w
    change thirdAtZero (fun z => referenceLift n k z+P z) u v w=0
    rw [thirdAtZero_add,h]
    linear_combination thirdAtZero (referenceLift n k) u v w*h2
  have hconst := (thirdAtZero_eq_zero_iff f).mp hq
  have hm : f ∈ saturatedOffsetGroup n k := by
    letI := observationModule n k
    refine (saturatedOffset_mem_iff n k f hf).mpr ⟨hconst,?_⟩
    apply quadratic_vanish_span S (saturatedPair n k) hspan f hf hconst
    intro u v huv
    have hd := (saturated_agreement_iff n hcard k P hb u v (hs u v huv)).mp (he u v huv) 0
    unfold f
    rw [secondDifference_add,hd]
    linear_combination secondDifference (referenceLift n k) u v 0*h2
  refine ⟨hm,?_⟩
  have hP : (fun z => referenceLift n k z+f z)=P := by
    funext z
    unfold f
    linear_combination referenceLift n k z*h2
  have hh := saturatedOffset_compatible n hn hcard k hk f hm
  rwa [hP] at hh

-- The hypotheses explicitly require degree at most three. Removing
-- this condition needs the higher-degree exclusion step.
theorem cubic_probe_sufficiency_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    (S : (K × traceDual n k) → (K × traceDual n k) → Prop)
    (hs : ∀ u v, S u v → saturatedPair n k u v)
    (hspan : letI := observationModule n k; wedgeSpan (saturatedPair n k) ≤ wedgeSpan S)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (he : ∀ u v, S u v →
      signedCorrelation P u v=signedCorrelation (referenceLift n k) u v)
    (a b : K × traceDual n k) (hz : signedCorrelation P a b=0)
    (hc : ∀ t u v z, secondDifference (firstDifference P t) u v z=
      secondDifference (firstDifference P t) u v 0) :
    (fun z => referenceLift n k z+P z) ∈ saturatedOffsetGroup n k ∧
      sameSignature P (referenceLift n k) := by
  rcases thirdAtZero_of_spanning_fromPolars n hn hcard k hk hpol S hs hspan P hb he hc with h | h
  · exact (constant_second_nonzero P a b ((thirdAtZero_eq_zero_iff P).mp h a b) hz).elim
  exact signature_of_matching_third n hn hcard k hk S hs hspan P hb he h

theorem cubic_probe_sufficiency [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (S : (K × traceDual n k) → (K × traceDual n k) → Prop)
    (hs : ∀ u v, S u v → saturatedPair n k u v)
    (hspan : letI := observationModule n k; wedgeSpan (saturatedPair n k) ≤ wedgeSpan S)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (he : ∀ u v, S u v →
      signedCorrelation P u v=signedCorrelation (referenceLift n k) u v)
    (a b : K × traceDual n k) (hz : signedCorrelation P a b=0)
    (hc : ∀ t u v z, secondDifference (firstDifference P t) u v z=
      secondDifference (firstDifference P t) u v 0) :
    (fun z => referenceLift n k z+P z) ∈ saturatedOffsetGroup n k ∧
      sameSignature P (referenceLift n k) := by
  exact cubic_probe_sufficiency_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) S hs hspan P hb he a b hz hc

-- The reference third difference has zero radical. This lets us
-- exclude higher degrees by induction on the number of nonperiods.
theorem reference_third_radical [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (u : K × traceDual n k)
    (h : ∀ v w, thirdAtZero (referenceLift n k) u v w=0) : u=0 := by
  rcases u with ⟨a,c⟩
  have hz : traceF n (0:K)=0 := by simp [traceF]
  have ha : a=0 := by
    apply translation_parameter_injective n hn hcard k a 0
    intro b
    apply (traceDual_rep_eq_iff n (by omega) hcard k _ _ hk).mp
    intro y
    have he := h (b,0) (0,y)
    rw [reference_third] at he
    simpa [cubeB,hz] using he
  have hc : (c:K)=0 := by
    refine (scalar_polar_zero_parameters n hn hcard k (c:K) 0 hk ?_).1
    intro x b
    have he := h (b,0) (x,0)
    rw [reference_third] at he
    simpa [hz] using he
  exact Prod.ext ha (Subtype.ext hc)

def varyingDirections {V : Type*} [AddCommGroup V] [Fintype V]
    (P : V → K) : Finset V := by
  classical
  exact Finset.univ.filter fun a => ∃ z, P (z+a)≠P z

theorem varyingDirections_mem {V : Type*} [AddCommGroup V] [Fintype V]
    (P : V → K) (a : V) : a ∈ varyingDirections P ↔ ∃ z, P (z+a)≠P z := by
  classical
  simp [varyingDirections]

theorem firstDifference_twice {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (P : V → K) (a : V) : firstDifference (firstDifference P a) a=0 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have ha : a+a=0 := by simpa only [two_smul] using ZModModule.char_nsmul_eq_zero 2 a
  funext z
  change P (z+a+a)+P (z+a)+(P (z+a)+P z)=0
  rw [add_assoc z a a,ha,add_zero]
  linear_combination (P z+P (z+a))*h2

theorem varyingDirections_lt {V : Type*} [AddCommGroup V] [Fintype V]
    [Module (ZMod 2) V] (P : V → K) (a : V) (ha : a ∈ varyingDirections P) :
    (varyingDirections (firstDifference P a)).card < (varyingDirections P).card := by
  have haa : a+a=0 := by simpa only [two_smul] using ZModModule.char_nsmul_eq_zero 2 a
  apply Finset.card_lt_card
  constructor
  · intro b hb
    obtain ⟨z,hz⟩ := (varyingDirections_mem _ b).mp hb
    apply (varyingDirections_mem P b).mpr
    by_contra h
    have hper (x : V) : P (x+b)=P x := by
      by_contra hn
      exact h ⟨x,hn⟩
    apply hz
    unfold firstDifference
    rw [show z+b+a=z+a+b by abel,hper (z+a),hper z]
  · intro he
    obtain ⟨z,hz⟩ := (varyingDirections_mem _ a).mp (he ha)
    apply hz
    unfold firstDifference
    rw [add_assoc z a a,haa,add_zero,add_comm]

theorem secondDifference_first_zero {V : Type*} [AddCommGroup V] (P : V → K)
    (a u v : V) (h : ∀ z, secondDifference P u v z=secondDifference P u v 0) :
    ∀ z, secondDifference (firstDifference P a) u v z=0 := by
  intro z
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  rw [second_first_commute,h (z+a),h z]
  linear_combination secondDifference P u v 0*h2

theorem thirdAtZero_of_constant_probes_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    (S : (K × traceDual n k) → (K × traceDual n k) → Prop)
    (hspan : letI := observationModule n k; wedgeSpan (saturatedPair n k) ≤ wedgeSpan S)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (he : ∀ u v, S u v → ∀ z, secondDifference P u v z=secondDifference P u v 0)
    (hc : ∀ a u v z, secondDifference (firstDifference P a) u v z=
      secondDifference (firstDifference P a) u v 0) :
    thirdAtZero P=0 ∨ thirdAtZero P=thirdAtZero (referenceLift n k) := by
  have hp (a) : thirdAtZero P a ∈ saturatedPolars n k := by
    letI := observationModule n k
    have hf (z) : bit (firstDifference P a z) := bit_add _ _ (hb (z+a)) (hb z)
    have h : firstDifference P a ∈ saturatedOffsetGroup n k := by
      refine (saturatedOffset_mem_iff n k _ hf).mpr ⟨hc a,?_⟩
      apply quadratic_vanish_span S (saturatedPair n k) hspan _ hf (hc a)
      exact fun u v huv => secondDifference_first_zero P a u v (he u v huv) 0
    obtain ⟨_,hh⟩ := h
    exact hh
  refine cubic_tensor_rigidity_fromPolars n hn hcard k hk hpol _ hp ?_ (thirdAtZero_swap P) ?_
  · intro u v x y
    obtain ⟨_,hL,_,_,_,_⟩ := hp x
    rw [thirdAtZero_swap P (u+v) x,hL,thirdAtZero_swap P x u,thirdAtZero_swap P x v]
  · intro u y
    obtain ⟨_,_,_,hsy,_,_⟩ := hp u
    obtain ⟨_,_,_,_,halt,_⟩ := hp y
    rw [hsy u y,thirdAtZero_swap P u y]
    exact halt u

theorem thirdAtZero_of_constant_probes [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (S : (K × traceDual n k) → (K × traceDual n k) → Prop)
    (hspan : letI := observationModule n k; wedgeSpan (saturatedPair n k) ≤ wedgeSpan S)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (he : ∀ u v, S u v → ∀ z, secondDifference P u v z=secondDifference P u v 0)
    (hc : ∀ a u v z, secondDifference (firstDifference P a) u v z=
      secondDifference (firstDifference P a) u v 0) :
    thirdAtZero P=0 ∨ thirdAtZero P=thirdAtZero (referenceLift n k) := by
  exact thirdAtZero_of_constant_probes_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) S hspan P hb he hc

-- Taking a difference preserves periods. Along a nonperiod, the
-- difference has strictly fewer nonperiods and is itself periodic in
-- that direction. A reference third derivative would contradict this.
theorem spanning_degree_bound_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    (S : (K × traceDual n k) → (K × traceDual n k) → Prop)
    (hspan : letI := observationModule n k; wedgeSpan (saturatedPair n k) ≤ wedgeSpan S)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (he : ∀ u v, S u v → ∀ z, secondDifference P u v z=secondDifference P u v 0) :
    ∀ t u v z, secondDifference (firstDifference P t) u v z=
      secondDifference (firstDifference P t) u v 0 := by
  letI := observationModule n k
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  suffices aux : ∀ m : ℕ, ∀ Q : (K × traceDual n k) → K,
      (∀ z, bit (Q z)) →
      (∀ u v, S u v → ∀ z, secondDifference Q u v z=secondDifference Q u v 0) →
      (varyingDirections Q).card=m →
      ∀ t u v z, secondDifference (firstDifference Q t) u v z=
        secondDifference (firstDifference Q t) u v 0 by
    exact aux _ P hb he rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Q hQ hS hm t
    apply (thirdAtZero_eq_zero_iff (firstDifference Q t)).mp
    by_cases ht : t ∈ varyingDirections Q
    · have hlt := varyingDirections_lt Q t ht
      rw [hm] at hlt
      have hbit (x) : bit (firstDifference Q t x) := bit_add _ _ (hQ (x+t)) (hQ x)
      have hzero (u v) (h : S u v) :=
        secondDifference_first_zero Q t u v (hS u v h)
      have hconst (u v) (h : S u v) (z) :
          secondDifference (firstDifference Q t) u v z=
          secondDifference (firstDifference Q t) u v 0 :=
        (hzero u v h z).trans (hzero u v h 0).symm
      have hc := ih _ hlt (firstDifference Q t) hbit hconst rfl
      rcases thirdAtZero_of_constant_probes_fromPolars n hn hcard k hk hpol S hspan _ hbit hconst hc with hz | hr
      · exact hz
      · have ht0 : t=0 := by
          apply reference_third_radical n hn hcard k hk
          intro v w
          rw [← hr]
          unfold thirdAtZero
          rw [firstDifference_twice]
          simp [secondDifference]
        obtain ⟨z,hz⟩ := (varyingDirections_mem Q t).mp ht
        rw [ht0,add_zero] at hz
        exact (hz rfl).elim
    · have hz : firstDifference Q t=0 := by
        funext z
        have heq : Q (z+t)=Q z := by
          by_contra hne
          exact ht ((varyingDirections_mem Q t).mpr ⟨z,hne⟩)
        change Q (z+t)+Q z=0
        rw [heq]
        linear_combination Q z*h2
      rw [hz]
      funext a u v
      simp [thirdAtZero,secondDifference,firstDifference]

theorem spanning_degree_bound [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (S : (K × traceDual n k) → (K × traceDual n k) → Prop)
    (hspan : letI := observationModule n k; wedgeSpan (saturatedPair n k) ≤ wedgeSpan S)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (he : ∀ u v, S u v → ∀ z, secondDifference P u v z=secondDifference P u v 0) :
    ∀ t u v z, secondDifference (firstDifference P t) u v z=
      secondDifference (firstDifference P t) u v 0 := by
  exact spanning_degree_bound_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) S hspan P hb he

-- There is no degree restriction on P here.
theorem spanning_probe_sufficiency_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    (S : (K × traceDual n k) → (K × traceDual n k) → Prop)
    (hs : ∀ u v, S u v → saturatedPair n k u v)
    (hspan : letI := observationModule n k; wedgeSpan (saturatedPair n k) ≤ wedgeSpan S)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (he : ∀ u v, S u v →
      signedCorrelation P u v=signedCorrelation (referenceLift n k) u v)
    (a b : K × traceDual n k) (hz : signedCorrelation P a b=0) :
    (fun z => referenceLift n k z+P z) ∈ saturatedOffsetGroup n k ∧
      sameSignature P (referenceLift n k) := by
  apply cubic_probe_sufficiency_fromPolars n hn hcard k hk hpol S hs hspan P hb he a b hz
  apply spanning_degree_bound_fromPolars n hn hcard k hk hpol S hspan P hb
  intro u v h z
  rcases hs u v h with hpos | hneg
  · have hp := (signedCorrelation_pos_iff P u v).mp ((he u v h).trans hpos)
    exact (hp z).trans (hp 0).symm
  · have hp := (signedCorrelation_neg_iff P hb u v).mp ((he u v h).trans hneg)
    exact (hp z).trans (hp 0).symm

theorem spanning_probe_sufficiency [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (S : (K × traceDual n k) → (K × traceDual n k) → Prop)
    (hs : ∀ u v, S u v → saturatedPair n k u v)
    (hspan : letI := observationModule n k; wedgeSpan (saturatedPair n k) ≤ wedgeSpan S)
    (P : (K × traceDual n k) → K) (hb : ∀ z, bit (P z))
    (he : ∀ u v, S u v →
      signedCorrelation P u v=signedCorrelation (referenceLift n k) u v)
    (a b : K × traceDual n k) (hz : signedCorrelation P a b=0) :
    (fun z => referenceLift n k z+P z) ∈ saturatedOffsetGroup n k ∧
      sameSignature P (referenceLift n k) := by
  exact spanning_probe_sufficiency_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) S hs hspan P hb he a b hz

def signatureFiber [Fintype K] (n : ℕ) (k : K) : Set ((K × traceDual n k) → K) :=
  {P | (∀ z, bit (P z)) ∧ sameSignature P (referenceLift n k)}

def translateOffset [Fintype K] (n : ℕ) (k : K) (f : saturatedOffsetGroup n k)
    (z : K × traceDual n k) : K := referenceLift n k z+f.val z

theorem signatureFiber_eq_range_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) :
    signatureFiber n k=Set.range (translateOffset n k) := by
  apply Set.ext
  intro P
  constructor
  · rintro ⟨hb,he⟩
    obtain ⟨a,ha⟩ := reference_zero_probe n hn hcard k hk
    have hz : signedCorrelation P (a,0) (1,0)=0 := (he _ _).trans ha
    have hf := (spanning_probe_sufficiency_fromPolars n hn hcard k hk hpol (saturatedPair n k)
      (fun _ _ h => h) le_rfl P hb (fun u v _ => he u v) (a,0) (1,0) hz).1
    refine ⟨⟨_,hf⟩,?_⟩
    funext z
    change referenceLift n k z+(referenceLift n k z+P z)=P z
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    linear_combination referenceLift n k z*h2
  · rintro ⟨f,rfl⟩
    refine ⟨?_,saturatedOffset_compatible n hn hcard k hk f.val f.property⟩
    have hb : ∀ z, bit (f.val z) := f.property.1
    exact fun z => bit_add _ _ (referenceLift_bit n hcard k z) (hb z)

theorem signatureFiber_eq_range [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    signatureFiber n k=Set.range (translateOffset n k) := by
  exact signatureFiber_eq_range_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk)

theorem signatureFiber_card_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) :
    Nat.card (signatureFiber n k)=2^(4*n) := by
  have hi : Function.Injective (translateOffset n k) := by
    intro f g h
    apply Subtype.ext
    funext z
    have hz := congrFun h z
    unfold translateOffset at hz
    exact add_left_cancel hz
  rw [signatureFiber_eq_range_fromPolars n hn hcard k hk hpol,← Nat.card_congr (Equiv.ofInjective _ hi)]
  exact saturatedOffset_card_fromPolars n hn hcard k hk hpol

theorem signatureFiber_card [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    Nat.card (signatureFiber n k)=2^(4*n) := by
  exact signatureFiber_card_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk)

-- Quotient only by input translations and binary affine additions.
def translationAffine {V : Type*} [AddCommGroup V] (P Q : V → K) : Prop :=
  ∃ (t : V) (d : K) (l : V →+ K), bit d ∧ (∀ z, bit (l z)) ∧
    ∀ z, P z=Q (z+t)+(d+l z)

theorem translationAffine_iff {V : Type*} [AddCommGroup V] (P Q : V → K)
    (hp : ∀ z, bit (P z)) (hq : ∀ z, bit (Q z)) :
    translationAffine P Q ↔
      ∃ t, ∀ u v, secondDifference P u v 0=secondDifference Q u v t := by
  have ht (t u v : V) :
      secondDifference (fun z => Q (z+t)) u v 0=secondDifference Q u v t := by
    simp only [secondDifference,zero_add]
    rw [show u+v+t=t+u+v by abel,add_comm u t,add_comm v t]
  constructor
  · rintro ⟨t,d,l,_,_,he⟩
    have h : P=(fun z => Q (z+t)+(d+l z)) := funext he
    refine ⟨t,fun u v => ?_⟩
    rw [h,secondDifference_add,affine_second_zero,add_zero,ht]
  · rintro ⟨t,he⟩
    obtain ⟨d,l,hd,hl,h⟩ := same_polar_affine P (fun z => Q (z+t))
      hp (fun z => hq _) (fun u v => (he u v).trans (ht t u v).symm)
    exact ⟨t,d,l,hd,hl,h⟩

def fiberRepresentative (n : ℕ) (k : K) (e : Bool) (z : K × traceDual n k) : K :=
  referenceLift n k z+quadraticPart n k (0,e,0) z

theorem fiberRepresentative_formula (n : ℕ) (k : K) (e : Bool) (z : K × traceDual n k) :
    fiberRepresentative n k e z=referenceLift n k z+
      (if e then (1:K) else 0)*traceF n ((k⁻¹)^3*z.1^9) := by
  have hz : traceF n (0:K)=0 := by simp [traceF]
  simp [fiberRepresentative,quadraticPart,crossOffset,cubeB,hz]

theorem quadraticPart_mem [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (p : traceDual n k × Bool × K) :
    quadraticPart n k p ∈ saturatedOffsetGroup n k := by
  refine ⟨quadraticPart_bit n hcard k p,?_⟩
  change (fun u v => secondDifference (quadraticPart n k p) u v 0) ∈ saturatedPolars n k
  simp only [quadraticPart_polar]
  exact explicitPolar_mem n hn hcard k hk p

theorem fiberRepresentative_mem_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) (e : Bool) :
    fiberRepresentative n k e ∈ signatureFiber n k := by
  rw [signatureFiber_eq_range_fromPolars n hn hcard k hk hpol]
  exact ⟨⟨_,quadraticPart_mem n hn hcard k hk (0,e,0)⟩,rfl⟩

theorem fiberRepresentative_mem [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) (e : Bool) :
    fiberRepresentative n k e ∈ signatureFiber n k := by
  exact fiberRepresentative_mem_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) e

theorem representative_second [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) (e : Bool)
    (t u v : K × traceDual n k) :
    secondDifference (fiberRepresentative n k e) u v t=
      secondDifference (referenceLift n k) u v 0+explicitPolar n k (t.2,e,t.1) u v := by
  have hc := ((saturatedOffset_mem_iff n k _ (quadraticPart_bit n hcard k (0,e,0))).mp
    (quadraticPart_mem n hn hcard k hk (0,e,0))).1
  unfold fiberRepresentative
  rw [secondDifference_add,hc u v t,quadraticPart_polar]
  have he : secondDifference (referenceLift n k) u v t=
      secondDifference (referenceLift n k) u v 0+thirdAtZero (referenceLift n k) t u v := by
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    unfold thirdAtZero
    rw [second_first_commute,zero_add]
    linear_combination -secondDifference (referenceLift n k) u v 0*h2
  rw [he]
  rcases t with ⟨a,c⟩
  rcases u with ⟨b,d⟩
  rcases v with ⟨x,y⟩
  rw [reference_third]
  have hcomm : cubeB x b=cubeB b x := by unfold cubeB; ring
  have hz : traceF n (0:K)=0 := by simp [traceF]
  have hb (z : K) : cubeB z 0=0 := by simp [cubeB]
  have h0 : ((0 : traceDual n k):K)=0 := rfl
  simp only [explicitPolar,h0,zero_mul,hb,mul_zero,hz,hcomm] <;> ring

theorem fiber_two_representatives_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    (P : (K × traceDual n k) → K) (hp : P ∈ signatureFiber n k) :
    ∃! e : Bool, translationAffine P (fiberRepresentative n k e) := by
  have hb : ∀ z, bit (P z) := hp.1
  have hr (e : Bool) : ∀ z, bit (fiberRepresentative n k e z) :=
    (fiberRepresentative_mem_fromPolars n hn hcard k hk hpol e).1
  obtain ⟨w,hw⟩ := trace_pairing_nonzero n (by omega) hcard k hk
  have he : ∃ p : traceDual n k × Bool × K, ∀ u v,
      secondDifference P u v 0=secondDifference (referenceLift n k) u v 0+
        explicitPolar n k p u v := by
    rw [signatureFiber_eq_range_fromPolars n hn hcard k hk hpol] at hp
    obtain ⟨f,hf⟩ := hp
    have hmem : f.val ∈ (saturatedOffsetGroup n k : Set ((K × traceDual n k) → K)) :=
      f.property
    rw [saturatedOffset_eq_range_fromPolars n hn hcard k w hk hpol hw] at hmem
    obtain ⟨q,hq⟩ := hmem
    refine ⟨q.1,?_⟩
    intro u v
    rw [← hf]
    unfold translateOffset
    rw [secondDifference_add,← hq,explicitOffset_polar]
  obtain ⟨⟨s,e,t⟩,he⟩ := he
  refine ⟨e,?_,?_⟩
  · apply (translationAffine_iff _ _ hb (hr e)).mpr
    refine ⟨(t,s),?_⟩
    intro u v
    rw [he,representative_second n hn hcard k hk]
  · intro b h
    obtain ⟨r,hr'⟩ := (translationAffine_iff _ _ hb (hr b)).mp h
    have hid : (r.2,b,r.1)=(s,e,t) := by
      apply explicitPolar_injective n hn hcard k hk
      funext u v
      have hx := hr' u v
      rw [he,representative_second n hn hcard k hk] at hx
      exact add_left_cancel hx.symm
    exact congrArg (fun p : traceDual n k × Bool × K => p.2.1) hid

theorem fiber_two_representatives [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (P : (K × traceDual n k) → K) (hp : P ∈ signatureFiber n k) :
    ∃! e : Bool, translationAffine P (fiberRepresentative n k e) := by
  exact fiber_two_representatives_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) P hp

def fiberSetoid [Fintype K] (n : ℕ) (k : K) : Setoid (signatureFiber n k) where
  r P Q := translationAffine P.val Q.val
  iseqv := by
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    constructor
    · intro P
      refine ⟨0,0,0,Or.inl rfl,fun _ => Or.inl rfl,?_⟩
      intro z
      simp
    · rintro P Q ⟨t,d,l,hd,hl,h⟩
      refine ⟨-t,d+l (-t),l,bit_add _ _ hd (hl _),hl,?_⟩
      intro z
      rw [h (z+ -t),show z+ -t+t=z by abel,map_add]
      linear_combination -(d+l z+l (-t))*h2
    · rintro P Q R ⟨t,d,l,hd,hl,h⟩ ⟨s,e,m,he,hm,g⟩
      refine ⟨t+s,d+e+m t,l+m,bit_add _ _ (bit_add _ _ hd he) (hm t),
        fun z => bit_add _ _ (hl z) (hm z),?_⟩
      intro z
      rw [h z,g (z+t),map_add,add_assoc z t s,AddMonoidHom.add_apply]
      ring

theorem signatureFiber_quotient_card_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) :
    Nat.card (Quotient (fiberSetoid n k))=2 := by
  let R : Bool → signatureFiber n k := fun e =>
    ⟨_,fiberRepresentative_mem_fromPolars n hn hcard k hk hpol e⟩
  let F : Bool → Quotient (fiberSetoid n k) :=
    fun e => Quotient.mk (fiberSetoid n k) (R e)
  have hi : Function.Injective F := by
    intro e b h
    change Quotient.mk (fiberSetoid n k) (R e)=Quotient.mk (fiberSetoid n k) (R b) at h
    have he : (fiberSetoid n k).r (R e) (R b) := Quotient.exact h
    have hr := fiber_two_representatives_fromPolars n hn hcard k hk hpol (R e).val (R e).property
    exact hr.unique ((fiberSetoid n k).refl (R e)) he
  have hs : Function.Surjective F := by
    intro q
    refine Quotient.inductionOn q ?_
    intro P
    obtain ⟨e,he,_⟩ := fiber_two_representatives_fromPolars n hn hcard k hk hpol P.val P.property
    refine ⟨e,?_⟩
    change Quotient.mk (fiberSetoid n k) (R e)=Quotient.mk (fiberSetoid n k) P
    symm
    apply Quotient.sound
    exact he
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩),Nat.card_eq_fintype_card,
    Fintype.card_bool]

theorem signatureFiber_quotient_card [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    Nat.card (Quotient (fiberSetoid n k))=2 := by
  exact signatureFiber_quotient_card_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk)

-- Milestone 4. A binary alternating form admits a quadratic primitive.
-- Accumulate its upper triangle one basis direction at a time.
theorem binary_polar_primitive {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (A : V → V → K)
    (hb : ∀ u v, bit (A u v))
    (hl : ∀ u v w, A (u+v) w=A u w+A v w)
    (hr : ∀ u v w, A u (v+w)=A u v+A u w)
    (hs : ∀ u v, A u v=A v u) (ha : ∀ u, A u u=0) :
    ∃ Q : V → K, (∀ z, bit (Q z)) ∧
      ∀ u v z, secondDifference Q u v z=A u v := by
  classical
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hz (v : V) : A 0 v=0 := by
    have h := hl 0 0 v
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let b := Module.finBasis (ZMod 2) V
  let I := Fin (Module.finrank (ZMod 2) V)
  let d (i : I) (x : V) := b.repr x i • b i
  let p (s : Finset I) (x : V) := ∑ i ∈ s, d i x
  have hd (i : I) (x y : V) : d i (x+y)=d i x+d i y := by
    simp only [d,map_add,Finsupp.add_apply,add_smul]
  have hp (s : Finset I) (x y : V) : p s (x+y)=p s x+p s y := by
    simp only [p,hd,Finset.sum_add_distrib]
  have hdiag (i : I) (x y : V) : A (d i x) (d i y)=0 := by
    have h : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
    unfold d
    rcases h (b.repr x i) with h1 | h1
    · rw [h1,zero_smul,hz]
    · rw [h1,one_smul]
      rcases h (b.repr y i) with h2' | h2'
      · rw [h2',zero_smul,hs,hz]
      · rw [h2',one_smul,ha]
  have aux (s : Finset I) : ∃ Q : V → K, (∀ z, bit (Q z)) ∧
      ∀ x y, Q (x+y)=Q x+Q y+A (p s x) (p s y) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0,fun _ => Or.inl rfl,?_⟩
      intro x y
      simp [p,hz]
    | @insert i s hi ih =>
      obtain ⟨Q,hQ,he⟩ := ih
      refine ⟨fun x => Q x+A (p s x) (d i x),fun x => bit_add _ _ (hQ x) (hb _ _),?_⟩
      intro x y
      have hu (z : V) : p (insert i s) z=d i z+p s z := by simp [p,hi]
      dsimp only
      rw [he,hp,hd,hu,hu]
      simp only [hl,hr,hdiag]
      rw [hs (d i x) (p s y)] <;> ring
  obtain ⟨Q,hQ,he⟩ := aux Finset.univ
  have htop (z : V) : p Finset.univ z=z := b.sum_repr z
  have h (x y : V) : Q (x+y)=Q x+Q y+A x y := by
    rw [he,htop,htop]
  refine ⟨Q,hQ,?_⟩
  intro u v z
  unfold secondDifference
  rw [h (z+u) v,h z u,h z v,hl]
  linear_combination (2*Q z+Q u+Q v+A z u+A z v)*h2

-- A proper image in the answer space costs at least one extra coordinate.
theorem binary_probe_dimension {W I : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Module.Finite (ZMod 2) W] [Fintype I]
    (U : Submodule (ZMod 2) W)
    (g : Module.Dual (ZMod 2) W →ₗ[ZMod 2] (I → ZMod 2))
    (hk : LinearMap.ker g ≤ U.dualAnnihilator)
    (hp : ¬ Function.Surjective g) :
    Module.finrank (ZMod 2) U+1 ≤ Fintype.card I := by
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have h2 := g.finrank_range_add_finrank_ker
  rw [Subspace.dual_finrank_eq] at h2
  have h3 := Submodule.finrank_mono hk
  have h4 := (LinearMap.range g).finrank_le
  have h5 : Module.finrank (ZMod 2) (LinearMap.range g) ≠
      Module.finrank (ZMod 2) (I → ZMod 2) := by
    intro he
    exact hp (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq he))
  rw [Module.finrank_pi] at h4 h5
  omega

def probeCertifies [Fintype K] (n : ℕ) (k : K) {I : Type*}
    (p : I → (K × traceDual n k) × (K × traceDual n k)) : Prop :=
  ∀ P : (K × traceDual n k) → K, (∀ z, bit (P z)) →
    (∀ i, signedCorrelation P (p i).1 (p i).2=
      signedCorrelation (referenceLift n k) (p i).1 (p i).2) →
    sameSignature P (referenceLift n k)

-- A nonsaturated row contributes no constraint on a quadratic offset.
section ProbeRows

variable {V I : Type*} [AddCommGroup V] [Module (ZMod 2) V]

def probeWedgeMap (S : V → V → Prop) (p : I → V × V) :
    Module.Dual (ZMod 2) (ExteriorAlgebra.exteriorPower (ZMod 2) 2 V) →ₗ[ZMod 2]
      (I → ZMod 2) := by
  classical
  let w (i : I) := if S (p i).1 (p i).2 then wedgePair (p i).1 (p i).2 else 0
  exact { toFun := fun f i => f (w i)
          map_add' := by intro f g; rfl
          map_smul' := by intro c f; rfl }

theorem probeWedgeMap_pos (S : V → V → Prop) (p : I → V × V)
    (f : Module.Dual (ZMod 2) (ExteriorAlgebra.exteriorPower (ZMod 2) 2 V))
    (i : I) (h : S (p i).1 (p i).2) :
    probeWedgeMap S p f i=f (wedgePair (p i).1 (p i).2) := by
  simp [probeWedgeMap,h]

theorem probeWedgeMap_neg (S : V → V → Prop) (p : I → V × V)
    (f : Module.Dual (ZMod 2) (ExteriorAlgebra.exteriorPower (ZMod 2) 2 V))
    (i : I) (h : ¬ S (p i).1 (p i).2) :
    probeWedgeMap S p f i=0 := by
  simp [probeWedgeMap,h]

theorem wedge_primitive [Module.Finite (ZMod 2) V] (ι : ZMod 2 →+* K)
    (f : Module.Dual (ZMod 2) (ExteriorAlgebra.exteriorPower (ZMod 2) 2 V)) :
    ∃ Q : V → K, (∀ z, bit (Q z)) ∧
      ∀ u v z, secondDifference Q u v z=ι (f (wedgePair u v)) := by
  obtain ⟨hb,hl,hr,hs,ha⟩ := readWedge_properties ι f
  exact binary_polar_primitive (readWedge ι f) hb hl hr hs ha

end ProbeRows

set_option maxHeartbeats 1600000 in
theorem certifying_probe_kernel [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) {I : Type*}
    (p : I → (K × traceDual n k) × (K × traceDual n k))
    (hc : probeCertifies n k p) :
    letI := observationModule n k
    LinearMap.ker (probeWedgeMap (saturatedPair n k) p) ≤
      (wedgeSpan (saturatedPair n k)).dualAnnihilator := by
  classical
  letI := observationModule n k
  intro f hf
  let ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  obtain ⟨Q,hQ,hpol⟩ := wedge_primitive ι f
  have hb := referenceLift_bit n hcard k
  let P := fun z => referenceLift n k z+Q z
  have hP (z) : bit (P z) := bit_add _ _ (hb z) (hQ z)
  have he : sameSignature P (referenceLift n k) := by
    apply hc P hP
    intro i
    unfold P
    rw [signedCorrelation_const_shift _ Q hb _ _ _
      ((readWedge_properties ι f).1 (p i).1 (p i).2) (hpol _ _)]
    by_cases h : saturatedPair n k (p i).1 (p i).2
    · have hg := congrFun (LinearMap.mem_ker.mp hf) i
      rw [probeWedgeMap_pos _ p f i h] at hg
      change f (wedgePair (p i).1 (p i).2)=0 at hg
      simp [readWedge,hg,bitSign]
    · rw [reference_zero_of_not_saturated n hn hcard k hk _ _ h,mul_zero]
  apply (wedgeSpan_annihilator_iff _ f).mpr
  intro u v hs
  have h := (saturated_agreement_iff n hcard k P hP u v hs).mp (he u v) 0
  unfold P at h
  rw [secondDifference_add,hpol] at h
  apply ι.injective
  rw [map_zero]
  exact add_left_cancel (h.trans (add_zero _).symm)

-- Surjectivity would give a quadratic candidate with the entire measured
-- sign pattern, although every quadratic fails a reference-zero test.
set_option maxHeartbeats 1600000 in
theorem certifying_probe_not_surjective [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) {I : Type*}
    (p : I → (K × traceDual n k) × (K × traceDual n k))
    (hc : probeCertifies n k p) :
    letI := observationModule n k
    ¬ Function.Surjective (probeWedgeMap (saturatedPair n k) p) := by
  classical
  letI := observationModule n k
  intro hsur
  let target (i : I) : ZMod 2 :=
    if signedCorrelation (referenceLift n k) (p i).1 (p i).2 =
      (Fintype.card (K × traceDual n k) : ℤ) then 0 else 1
  obtain ⟨f,hf⟩ := hsur target
  let ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  obtain ⟨Q,hQ,hpol⟩ := wedge_primitive ι f
  apply quadratic_candidate_excluded n hn hcard k hk Q
    (fun u v z => (hpol u v z).trans (hpol u v 0).symm)
  apply hc Q hQ
  intro i
  have hg := congrFun hf i
  by_cases hs : saturatedPair n k (p i).1 (p i).2
  · rw [probeWedgeMap_pos _ p f i hs] at hg
    by_cases hp : signedCorrelation (referenceLift n k) (p i).1 (p i).2 =
        (Fintype.card (K × traceDual n k) : ℤ)
    · rw [hp]
      apply (signedCorrelation_pos_iff Q _ _).mpr
      intro z
      rw [hpol,hg]
      unfold target
      rw [if_pos hp,map_zero]
    · have hm := Or.resolve_left hs hp
      rw [hm]
      apply (signedCorrelation_neg_iff Q hQ _ _).mpr
      intro z
      rw [hpol,hg]
      unfold target
      rw [if_neg hp,map_one]
  · have hp : signedCorrelation (referenceLift n k) (p i).1 (p i).2 ≠
        (Fintype.card (K × traceDual n k) : ℤ) := fun h => hs (Or.inl h)
    rw [probeWedgeMap_neg _ p f i hs] at hg
    unfold target at hg
    rw [if_neg hp] at hg
    exact (zero_ne_one hg).elim

set_option maxHeartbeats 1600000 in
theorem fixed_probe_lower_bound_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) {I : Type*} [Fintype I]
    (p : I → (K × traceDual n k) × (K × traceDual n k))
    (hc : probeCertifies n k p) :
    Nat.choose (2*n-1) 2 - 2*n + 1 ≤ Fintype.card I := by
  letI := observationModule n k
  have hr : Module.finrank (ZMod 2) (wedgeSpan (saturatedPair n k)) =
      Nat.choose (2*n-1) 2 - 2*n := saturatedWedge_rank_fromPolars n hn hcard k hk hpol
  rw [← hr]
  exact binary_probe_dimension _ (probeWedgeMap (saturatedPair n k) p)
    (certifying_probe_kernel n hn hcard k hk p hc)
    (certifying_probe_not_surjective n hn hcard k hk p hc)

theorem fixed_probe_lower_bound [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) {I : Type*} [Fintype I]
    (p : I → (K × traceDual n k) × (K × traceDual n k))
    (hc : probeCertifies n k p) :
    Nat.choose (2*n-1) 2 - 2*n + 1 ≤ Fintype.card I := by
  exact fixed_probe_lower_bound_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) p hc

-- Over the binary field this condition says the two directions are independent.
def independentProbe {V : Type*} [Zero V] (u v : V) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v

theorem independent_of_wedge_ne_zero {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (u v : V) (h : wedgePair u v ≠ 0) :
    independentProbe u v := by
  refine ⟨fun hu => h ?_,fun hv => h ?_,fun he => h ?_⟩
  · exact (exteriorPower.ιMulti (ZMod 2) 2).map_coord_zero (m := ![u,v]) 0 hu
  · exact (exteriorPower.ιMulti (ZMod 2) 2).map_coord_zero (m := ![u,v]) 1 hv
  · exact (exteriorPower.ιMulti (ZMod 2) 2).map_eq_zero_of_eq ![u,v]
      (i:=0) (j:=1) he (by decide)

set_option maxHeartbeats 1600000 in
theorem wedge_basis_probes {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (S : V → V → Prop) (r : ℕ)
    (hr : Module.finrank (ZMod 2) (wedgeSpan S)=r) :
    ∃ p : Fin r → V × V,
      (∀ i, S (p i).1 (p i).2) ∧
      (∀ i, independentProbe (p i).1 (p i).2) ∧
      wedgeSpan S ≤ wedgeSpan (fun u v => ∃ i, p i=(u,v)) := by
  classical
  let W := ExteriorAlgebra.exteriorPower (ZMod 2) 2 V
  let A : Set W := {z | ∃ u v, S u v ∧ wedgePair u v=z}
  have hA : A.Finite := by
    apply (Set.finite_range (fun q : V × V => wedgePair q.1 q.2)).subset
    rintro _ ⟨u,v,_,rfl⟩
    exact ⟨(u,v),rfl⟩
  have h0 := linearIndepOn_empty (ZMod 2) (id : W → W)
  let B := h0.extend (Set.empty_subset A)
  have hBA : B ⊆ A := h0.extend_subset _
  have hB : LinearIndepOn (ZMod 2) id B := h0.linearIndepOn_extend _
  have hspan : Submodule.span (ZMod 2) B=wedgeSpan S := h0.span_extend_eq_span _
  letI := (hA.subset hBA).fintype
  have hcard : Fintype.card B=r := by
    rw [← hr,← hspan,finrank_span_set_eq_card hB,Set.toFinset_card]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  have hex (i : Fin r) : ∃ u v, S u v ∧ wedgePair u v=(e i).val :=
    hBA (e i).property
  choose u v hs he using hex
  refine ⟨fun i => (u i,v i),hs,?_,?_⟩
  · intro i
    apply independent_of_wedge_ne_zero
    rw [he]
    exact hB.ne_zero (e i).property
  · rw [← hspan]
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
    exact Submodule.subset_span ⟨u i,v i,⟨i,rfl⟩,(he i).trans (congrArg Subtype.val hi)⟩

theorem independent_zero_probe [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    ∃ a b : K × traceDual n k, independentProbe a b ∧
      signedCorrelation (referenceLift n k) a b=0 := by
  obtain ⟨a,ha⟩ := reference_zero_probe n hn hcard k hk
  have hne : cubeB a 1 ≠ 0 := by
    intro he
    have hs := saturated_of_mixed_zero n hcard k a 1 0 0
      (Or.inl he) (by intro x; simp [mixedLinear,traceF])
    have hp : (0:ℤ) < Fintype.card (K × traceDual n k) := by
      exact_mod_cast Fintype.card_pos
    unfold saturatedPair at hs
    rw [ha] at hs
    omega
  refine ⟨(a,0),(1,0),⟨?_,?_,?_⟩,ha⟩
  · intro h
    have he : a=0 := congrArg Prod.fst h
    exact hne (by simp [cubeB,he])
  · intro h
    exact one_ne_zero (show (1:K)=0 from congrArg Prod.fst h)
  · intro h
    have he : a=1 := congrArg Prod.fst h
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    apply hne
    rw [he]
    unfold cubeB
    linear_combination h2

set_option maxHeartbeats 1600000 in
theorem optimal_probe_family_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) :
    ∃ p : Option (Fin (Nat.choose (2*n-1) 2 - 2*n)) →
        (K × traceDual n k) × (K × traceDual n k),
      (∀ i, independentProbe (p i).1 (p i).2) ∧
      (∀ i, saturatedPair n k (p (some i)).1 (p (some i)).2) ∧
      signedCorrelation (referenceLift n k) (p none).1 (p none).2=0 ∧
      probeCertifies n k p := by
  letI := observationModule n k
  obtain ⟨q,hs,hi,hspan⟩ := wedge_basis_probes (saturatedPair n k)
    (Nat.choose (2*n-1) 2 - 2*n) (saturatedWedge_rank_fromPolars n hn hcard k hk hpol)
  obtain ⟨a,b,hab,hz⟩ := independent_zero_probe n hn hcard k hk
  refine ⟨fun i => Option.elim i (a,b) q,?_,hs,hz,?_⟩
  · rintro (_|i)
    · exact hab
    · exact hi i
  · intro P hb he
    have hs' : ∀ u v, (∃ i, q i=(u,v)) → saturatedPair n k u v := by
      rintro u v ⟨i,h⟩
      simpa only [h] using hs i
    have he' : ∀ u v, (∃ i, q i=(u,v)) →
        signedCorrelation P u v=signedCorrelation (referenceLift n k) u v := by
      rintro u v ⟨i,h⟩
      have hi' : signedCorrelation P (q i).1 (q i).2=
          signedCorrelation (referenceLift n k) (q i).1 (q i).2 := he (some i)
      simpa only [h] using hi'
    exact (spanning_probe_sufficiency_fromPolars n hn hcard k hk hpol _ hs' hspan P hb he' a b
      ((he none).trans hz)).2

theorem optimal_probe_family [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    ∃ p : Option (Fin (Nat.choose (2*n-1) 2 - 2*n)) →
        (K × traceDual n k) × (K × traceDual n k),
      (∀ i, independentProbe (p i).1 (p i).2) ∧
      (∀ i, saturatedPair n k (p (some i)).1 (p (some i)).2) ∧
      signedCorrelation (referenceLift n k) (p none).1 (p none).2=0 ∧
      probeCertifies n k p := by
  exact optimal_probe_family_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk)

theorem aggregate_probe_count (n : ℕ) (hn : 7 ≤ n) :
    Nat.choose (2*n-1) 2 - 2*n + 1=2*n^2-5*n+2 := by
  rw [Nat.choose_two_right]
  have h : (2*n-1)*(2*n-1-1)+6*n=4*n^2+2 := by
    zify [show 1 ≤ 2*n by omega,show 1 ≤ 2*n-1 by omega]
    ring
  have hl : 5*n ≤ 2*n^2 := by nlinarith
  omega

-- State the minimum using exactly m labelled probes. Reindex the basis
-- and extra zero observation by a single finite interval.
set_option maxHeartbeats 1200000 in
theorem exact_fixed_probe_minimum_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) :
    IsLeast {m : ℕ | ∃ p : Fin m → (K × traceDual n k) × (K × traceDual n k),
      (∀ i, independentProbe (p i).1 (p i).2) ∧ probeCertifies n k p}
      (2*n^2-5*n+2) := by
  classical
  constructor
  · obtain ⟨q,hi,_,_,hc⟩ := optimal_probe_family_fromPolars n hn hcard k hk hpol
    have hsize : Fintype.card (Option (Fin (Nat.choose (2*n-1) 2 - 2*n))) =
        2*n^2-5*n+2 := by
      rw [Fintype.card_option,Fintype.card_fin,aggregate_probe_count n hn]
    let e := Fintype.equivFinOfCardEq hsize
    refine ⟨fun i => q (e.symm i),fun i => hi (e.symm i),?_⟩
    intro P hb he
    apply hc P hb
    intro i
    simpa only [Equiv.symm_apply_apply] using he (e i)
  · rintro m ⟨p,_,hc⟩
    have h := fixed_probe_lower_bound_fromPolars n hn hcard k hk hpol p hc
    rwa [Fintype.card_fin,aggregate_probe_count n hn] at h

theorem exact_fixed_probe_minimum [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    IsLeast {m : ℕ | ∃ p : Fin m → (K × traceDual n k) × (K × traceDual n k),
      (∀ i, independentProbe (p i).1 (p i).2) ∧ probeCertifies n k p}
      (2*n^2-5*n+2) := by
  exact exact_fixed_probe_minimum_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk)

-- A strategy chooses the next pair, or halts, from the signed answers
-- seen so far. At a halt it decides whether to accept that history.
-- The list records actual probes, including any repetitions.
def acceptingPath {V : Type*} [AddCommGroup V] [Fintype V]
    (query : List ℤ → Option (V × V)) (accept : List ℤ → Bool)
    (P : V → K) : List ℤ → List (V × V) → Prop
  | history, [] => query history=none ∧ accept history=true
  | history, q :: qs => query history=some q ∧
      acceptingPath query accept P
        (history ++ [signedCorrelation P q.1 q.2]) qs

theorem acceptingPath_replay {V : Type*} [AddCommGroup V] [Fintype V]
    (query : List ℤ → Option (V × V)) (accept : List ℤ → Bool)
    (P Q : V → K) (history : List ℤ) (qs : List (V × V))
    (hp : acceptingPath query accept P history qs)
    (he : ∀ q ∈ qs, signedCorrelation Q q.1 q.2=signedCorrelation P q.1 q.2) :
    acceptingPath query accept Q history qs := by
  induction qs generalizing history with
  | nil =>
    simpa only [acceptingPath] using hp
  | cons q qs ih =>
    rw [acceptingPath] at hp ⊢
    refine ⟨hp.1,?_⟩
    rw [he q List.mem_cons_self]
    exact ih _ hp.2 (fun x hx => he x (List.mem_cons_of_mem _ hx))

-- Soundness on accepting paths and a single accepting reference run
-- suffice. No termination or fixed budget on other inputs is required.
theorem reference_path_certifies [Fintype K] (n : ℕ) (k : K)
    (query : List ℤ → Option ((K × traceDual n k) × (K × traceDual n k)))
    (accept : List ℤ → Bool)
    (sound : ∀ P : (K × traceDual n k) → K, (∀ z, bit (P z)) →
      ∀ qs, acceptingPath query accept P [] qs → sameSignature P (referenceLift n k))
    (qs : List ((K × traceDual n k) × (K × traceDual n k)))
    (hp : acceptingPath query accept (referenceLift n k) [] qs) :
    probeCertifies n k qs.get := by
  intro P hb he
  apply sound P hb qs
  apply acceptingPath_replay query accept (referenceLift n k) P [] qs hp
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
  exact he i

theorem deterministic_adaptive_probe_lower_bound_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    (query : List ℤ → Option ((K × traceDual n k) × (K × traceDual n k)))
    (accept : List ℤ → Bool)
    (sound : ∀ P : (K × traceDual n k) → K, (∀ z, bit (P z)) →
      ∀ qs, acceptingPath query accept P [] qs → sameSignature P (referenceLift n k))
    (qs : List ((K × traceDual n k) × (K × traceDual n k)))
    (hp : acceptingPath query accept (referenceLift n k) [] qs) :
    2*n^2-5*n+2 ≤ qs.length := by
  have h := fixed_probe_lower_bound_fromPolars n hn hcard k hk hpol qs.get
    (reference_path_certifies n k query accept sound qs hp)
  rwa [Fintype.card_fin,aggregate_probe_count n hn] at h

theorem deterministic_adaptive_probe_lower_bound [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (query : List ℤ → Option ((K × traceDual n k) × (K × traceDual n k)))
    (accept : List ℤ → Bool)
    (sound : ∀ P : (K × traceDual n k) → K, (∀ z, bit (P z)) →
      ∀ qs, acceptingPath query accept P [] qs → sameSignature P (referenceLift n k))
    (qs : List ((K × traceDual n k) × (K × traceDual n k)))
    (hp : acceptingPath query accept (referenceLift n k) [] qs) :
    2*n^2-5*n+2 ≤ qs.length := by
  exact deterministic_adaptive_probe_lower_bound_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) query accept sound qs hp

-- A fixed schedule is a deterministic strategy which uses only the
-- history length to choose its next probe.
def scheduledQuery {V : Type*} (schedule : List (V × V)) (history : List ℤ) :
    Option (V × V) := (schedule.drop history.length).head?

theorem scheduled_path_iff {V : Type*} [AddCommGroup V] [Fintype V]
    (schedule : List (V × V)) (accept : List ℤ → Bool) (P : V → K)
    (history : List ℤ) (qs : List (V × V)) :
    acceptingPath (scheduledQuery schedule) accept P history qs ↔
      schedule.drop history.length=qs ∧
      accept (history ++ qs.map (fun q => signedCorrelation P q.1 q.2))=true := by
  induction qs generalizing history with
  | nil => simp [acceptingPath,scheduledQuery]
  | cons q qs ih =>
    rw [acceptingPath,ih,List.length_append,List.length_singleton,← List.drop_drop]
    unfold scheduledQuery
    cases h : schedule.drop history.length <;> simp [and_assoc]

-- A cost is attainable if a strategy uses valid pairs, accepts exactly
-- the signature fiber among binary inputs, and accepts the reference
-- after that many probes.
def adaptiveProbeCosts [Fintype K] (n : ℕ) (k : K) : Set ℕ :=
  {m | ∃ (query : List ℤ → Option ((K × traceDual n k) × (K × traceDual n k)))
      (accept : List ℤ → Bool),
      (∀ history q, query history=some q → independentProbe q.1 q.2) ∧
      (∀ P : (K × traceDual n k) → K, (∀ z, bit (P z)) →
        ((∃ qs, acceptingPath query accept P [] qs) ↔ sameSignature P (referenceLift n k))) ∧
      ∃ qs, acceptingPath query accept (referenceLift n k) [] qs ∧ qs.length=m}

theorem fixed_schedule_adaptive_cost [Fintype K] (n : ℕ) (k : K) {m : ℕ}
    (p : Fin m → (K × traceDual n k) × (K × traceDual n k))
    (hi : ∀ i, independentProbe (p i).1 (p i).2) (hc : probeCertifies n k p) :
    m ∈ adaptiveProbeCosts n k := by
  classical
  let s := List.ofFn p
  let accept := fun history : List ℤ =>
    decide (history=s.map (fun q => signedCorrelation (referenceLift n k) q.1 q.2))
  refine ⟨scheduledQuery s,accept,?_,?_,s,?_,List.length_ofFn⟩
  · intro history q hq
    have hm : q ∈ s.drop history.length := List.mem_of_head? hq
    have hs : q ∈ s := by
      rw [← List.take_append_drop history.length s]
      exact List.mem_append.mpr (Or.inr hm)
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact hi i
  · intro P hb
    constructor
    · rintro ⟨qs,hqs⟩
      rw [scheduled_path_iff] at hqs
      have he : s=qs := by simpa using hqs.1
      subst qs
      have ht : s.map (fun q => signedCorrelation P q.1 q.2)=
          s.map (fun q => signedCorrelation (referenceLift n k) q.1 q.2) := by
        simpa [accept] using hqs.2
      apply hc P hb
      intro i
      exact List.map_eq_map_iff.mp ht (p i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro he
      refine ⟨s,?_⟩
      rw [scheduled_path_iff]
      have ht : s.map (fun q => signedCorrelation P q.1 q.2)=
          s.map (fun q => signedCorrelation (referenceLift n k) q.1 q.2) :=
        List.map_eq_map_iff.mpr (fun q _ => he q.1 q.2)
      simp [accept,ht]
  · rw [scheduled_path_iff]
    simp [accept]

theorem exact_adaptive_probe_minimum_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) :
    IsLeast (adaptiveProbeCosts n k) (2*n^2-5*n+2) := by
  constructor
  · obtain ⟨p,hi,hc⟩ := (exact_fixed_probe_minimum_fromPolars n hn hcard k hk hpol).1
    exact fixed_schedule_adaptive_cost n k p hi hc
  · rintro m ⟨query,accept,_,he,qs,hq,rfl⟩
    exact deterministic_adaptive_probe_lower_bound_fromPolars n hn hcard k hk hpol query accept
      (fun P hb path hp => (he P hb).mp ⟨path,hp⟩) qs hq

theorem exact_adaptive_probe_minimum [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    IsLeast (adaptiveProbeCosts n k) (2*n^2-5*n+2) := by
  exact exact_adaptive_probe_minimum_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk)

-- Expose the full fiber in the manuscript's coordinates, including
-- uniqueness after fixing a normalization of the affine parameters.
theorem signatureFiber_explicit_iff_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k w : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    (hw : traceF n (w*k)=1) (P : (K × traceDual n k) → K) :
    P ∈ signatureFiber n k ↔
      ∃! p, ∀ z, P z=referenceLift n k z+explicitOffset n k w p z := by
  rw [signatureFiber_eq_range_fromPolars n hn hcard k hk hpol]
  have hr := saturatedOffset_eq_range_fromPolars n hn hcard k w hk hpol hw
  constructor
  · rintro ⟨f,rfl⟩
    have hf : f.val ∈ Set.range (explicitOffset n k w) := by
      rw [← hr]
      exact f.property
    obtain ⟨p,hp⟩ := hf
    refine ⟨p,?_,?_⟩
    · intro z
      unfold translateOffset
      rw [hp]
    · intro q hq
      apply explicitOffset_injective n hn hcard k w hk hw
      rw [hp]
      funext z
      exact (add_left_cancel (show referenceLift n k z+f.val z =
        referenceLift n k z+explicitOffset n k w q z from hq z)).symm
  · rintro ⟨p,hp,_⟩
    have hf : explicitOffset n k w p ∈
        (saturatedOffsetGroup n k : Set ((K × traceDual n k) → K)) := by
      rw [hr]
      exact ⟨p,rfl⟩
    exact ⟨⟨_,hf⟩,funext (fun z => (hp z).symm)⟩

theorem signatureFiber_explicit_iff [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k w : K) (hk : k≠0)
    (hw : traceF n (w*k)=1) (P : (K × traceDual n k) → K) :
    P ∈ signatureFiber n k ↔
      ∃! p, ∀ z, P z=referenceLift n k z+explicitOffset n k w p z := by
  exact signatureFiber_explicit_iff_fromPolars n hn hcard k w hk
    (saturatedPolars_eq_range n hn hcard k hk) hw P

-- Section 6. A dependency among wedges gives the same dependency
-- among the second differences of every binary quadratic function.
theorem quadratic_wedge_relation {V I : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (P : V → K) (hb : ∀ z, bit (P z))
    (hq : ∀ u v z, secondDifference P u v z=secondDifference P u v 0)
    (p : I → V × V) (t : Finset I)
    (hw : (∑ i ∈ t, wedgePair (p i).1 (p i).2)=0) :
    (∑ i ∈ t, secondDifference P (p i).1 (p i).2 0)=0 := by
  let ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  obtain ⟨g,hg⟩ := quadratic_wedge_representation ι P hb hq
  calc
    _ = ∑ i ∈ t, ι (g (wedgePair (p i).1 (p i).2)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (congrFun (congrFun hg (p i).1) (p i).2).symm
    _ = 0 := by rw [← map_sum,← map_sum,hw,map_zero,map_zero]

-- The augmented rank test can be witnessed by an explicit subset t.
-- The wedge rows sum to zero, but the reference parity bits sum to one.
set_option maxHeartbeats 1600000 in
theorem saturated_certificate_of_odd_relation_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) {I : Type*}
    (p : I → (K × traceDual n k) × (K × traceDual n k))
    (hs : ∀ i, saturatedPair n k (p i).1 (p i).2)
    (hrank : letI := observationModule n k
             Module.finrank (ZMod 2) (wedgeSpan (fun u v => ∃ i, p i=(u,v))) =
               Nat.choose (2*n-1) 2 - 2*n)
    (t : Finset I)
    (hw : letI := observationModule n k
          (∑ i ∈ t, wedgePair (p i).1 (p i).2)=0)
    (ho : (∑ i ∈ t, secondDifference (referenceLift n k) (p i).1 (p i).2 0)=1) :
    probeCertifies n k p := by
  letI := observationModule n k
  let S := fun u v => ∃ i, p i=(u,v)
  have hs' : ∀ u v, S u v → saturatedPair n k u v := by
    rintro u v ⟨i,h⟩
    simpa only [h] using hs i
  have hle : wedgeSpan S ≤ wedgeSpan (saturatedPair n k) := by
    apply Submodule.span_mono
    rintro _ ⟨u,v,h,rfl⟩
    exact ⟨u,v,hs' u v h,rfl⟩
  have hspan : wedgeSpan (saturatedPair n k) ≤ wedgeSpan S := by
    have hr : Module.finrank (ZMod 2) (wedgeSpan (saturatedPair n k)) =
        Nat.choose (2*n-1) 2 - 2*n := saturatedWedge_rank_fromPolars n hn hcard k hk hpol
    have hr' : Module.finrank (ZMod 2) (wedgeSpan S) =
        Nat.choose (2*n-1) 2 - 2*n := hrank
    exact (Submodule.eq_of_le_of_finrank_eq hle (hr'.trans hr.symm)).ge
  intro P hb he
  have he' : ∀ u v, S u v →
      signedCorrelation P u v=signedCorrelation (referenceLift n k) u v := by
    rintro u v ⟨i,h⟩
    simpa only [h] using he i
  have hc : ∀ a u v z, secondDifference (firstDifference P a) u v z=
      secondDifference (firstDifference P a) u v 0 := by
    apply spanning_degree_bound_fromPolars n hn hcard k hk hpol S hspan P hb
    intro u v h z
    rcases hs' u v h with hpos | hneg
    · have hp := (signedCorrelation_pos_iff P u v).mp ((he' u v h).trans hpos)
      exact (hp z).trans (hp 0).symm
    · have hp := (signedCorrelation_neg_iff P hb u v).mp ((he' u v h).trans hneg)
      exact (hp z).trans (hp 0).symm
  rcases thirdAtZero_of_spanning_fromPolars n hn hcard k hk hpol S hs' hspan P hb he' hc with h | h
  · have hz := quadratic_wedge_relation P hb ((thirdAtZero_eq_zero_iff P).mp h) p t hw
    have heq : (∑ i ∈ t, secondDifference P (p i).1 (p i).2 0) =
        ∑ i ∈ t, secondDifference (referenceLift n k) (p i).1 (p i).2 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (saturated_agreement_iff n hcard k P hb _ _ (hs i)).mp (he i) 0
    exact (zero_ne_one (hz.symm.trans (heq.trans ho))).elim
  · exact (signature_of_matching_third n hn hcard k hk S hs' hspan P hb he' h).2

theorem saturated_certificate_of_odd_relation [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) {I : Type*}
    (p : I → (K × traceDual n k) × (K × traceDual n k))
    (hs : ∀ i, saturatedPair n k (p i).1 (p i).2)
    (hrank : letI := observationModule n k
             Module.finrank (ZMod 2) (wedgeSpan (fun u v => ∃ i, p i=(u,v))) =
               Nat.choose (2*n-1) 2 - 2*n)
    (t : Finset I)
    (hw : letI := observationModule n k
          (∑ i ∈ t, wedgePair (p i).1 (p i).2)=0)
    (ho : (∑ i ∈ t, secondDifference (referenceLift n k) (p i).1 (p i).2 0)=1) :
    probeCertifies n k p := by
  exact saturated_certificate_of_odd_relation_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) p hs hrank t hw ho

-- Section 6. The quotient dual changes contragrediently under scaling.
def cubeScale (n : ℕ) (k l s : K) (hs : s ≠ 0) (hl : l=s^3*k) :
    (K × traceDual n k) ≃+ (K × traceDual n l) where
  toFun z := (s*z.1, ⟨(z.2:K)/s^3, by
    change traceF n (((z.2:K)/s^3)*l)=0
    rw [hl,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hs)]
    exact z.2.property⟩)
  invFun z := (z.1/s, ⟨(z.2:K)*s^3, by
    change traceF n ((z.2:K)*s^3*k)=0
    rw [mul_assoc,← hl]
    exact z.2.property⟩)
  left_inv z := by
    apply Prod.ext
    · change s*z.1/s=z.1
      field_simp
    · apply Subtype.ext
      exact div_mul_cancel₀ (z.2:K) (pow_ne_zero 3 hs)
  right_inv z := by
    apply Prod.ext
    · change s*(z.1/s)=z.1
      field_simp
    · apply Subtype.ext
      change (z.2:K)*s^3/s^3=(z.2:K)
      field_simp
  map_add' z w := by
    apply Prod.ext
    · exact mul_add s z.1 w.1
    · apply Subtype.ext
      exact add_div (z.2:K) (w.2:K) (s^3)

theorem cubeScale_reference (n : ℕ) (k l s : K) (hs : s ≠ 0) (hl : l=s^3*k)
    (z : K × traceDual n k) :
    referenceLift n l (cubeScale n k l s hs hl z)=referenceLift n k z := by
  change traceF n (((z.2:K)/s^3)*(s*z.1)^3)=traceF n ((z.2:K)*z.1^3)
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hs)]

theorem correlation_pullback {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Fintype V] [Fintype W] (e : V ≃+ W) (P : W → K) (u v : V) :
    signedCorrelation (fun z => P (e z)) u v=signedCorrelation P (e u) (e v) := by
  unfold signedCorrelation
  let f := fun z => bitSign (secondDifference P (e u) (e v) z)
  calc
    _ = ∑ z : V, f (e z) := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [f,secondDifference,map_add]
    _ = _ := Equiv.sum_comp e.toEquiv f

theorem cubeScale_correlation [Fintype K] (n : ℕ) (k l s : K) (hs : s ≠ 0)
    (hl : l=s^3*k) (u v : K × traceDual n k) :
    signedCorrelation (referenceLift n l) (cubeScale n k l s hs hl u)
      (cubeScale n k l s hs hl v)=signedCorrelation (referenceLift n k) u v := by
  rw [← correlation_pullback]
  simp only [cubeScale_reference]

-- The index set is preserved. No new query, including a zero probe, is added.
def saturatedCertificate [Fintype K] (n : ℕ) (k : K) (m : ℕ) : Prop :=
  ∃ p : Fin m → (K × traceDual n k) × (K × traceDual n k),
    (∀ i, independentProbe (p i).1 (p i).2) ∧
    (∀ i, saturatedPair n k (p i).1 (p i).2) ∧ probeCertifies n k p

theorem saturatedCertificate_scale [Fintype K] (n : ℕ) (k l s : K)
    (hs : s ≠ 0) (hl : l=s^3*k) (m : ℕ) (hc : saturatedCertificate n k m) :
    saturatedCertificate n l m := by
  obtain ⟨p,hi,ht,hp⟩ := hc
  let e := cubeScale n k l s hs hl
  have hr (u v) : signedCorrelation (referenceLift n l) (e u) (e v)=
      signedCorrelation (referenceLift n k) u v := cubeScale_correlation n k l s hs hl u v
  refine ⟨fun i => (e (p i).1,e (p i).2),?_,?_,?_⟩
  · intro i
    obtain ⟨ha,hb,hd⟩ := hi i
    exact ⟨fun h => ha (e.injective (h.trans (map_zero e).symm)),
      fun h => hb (e.injective (h.trans (map_zero e).symm)),
      fun h => hd (e.injective h)⟩
  · intro i
    change saturatedPair n l (e (p i).1) (e (p i).2)
    unfold saturatedPair
    rw [hr,← Fintype.card_congr e.toEquiv]
    exact ht i
  · intro P hb he
    have he' : sameSignature (fun z => P (e z)) (referenceLift n k) := by
      apply hp _ (fun z => hb (e z))
      intro i
      rw [correlation_pullback]
      exact (he i).trans (hr _ _)
    intro a b
    obtain ⟨u,rfl⟩ := e.surjective a
    obtain ⟨v,rfl⟩ := e.surjective b
    rw [hr,← correlation_pullback]
    exact he' u v

-- A character equality suffices for transport when the field has 3*d units.
theorem equal_cube_character [Fintype K] (d : ℕ) (hd : 0 < d)
    (hsize : Fintype.card K-1=3*d) (a b : K) (ha : a≠0) (hb : b≠0)
    (he : a^d=b^d) : ∃ s : K, s≠0 ∧ a=s^3*b := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have ho : orderOf g=3*d := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_units,Nat.card_eq_fintype_card]
    exact hsize
  let v := Units.mk0 (a/b) (div_ne_zero ha hb)
  have hv : v^d=1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    change (a/b)^d=1
    rw [div_pow,he,div_self (pow_ne_zero _ hb)]
  simp_rw [← mem_powers_iff_mem_zpowers] at hg
  obtain ⟨j,hj⟩ := hg v
  change g^j=v at hj
  have hdvd : orderOf g ∣ j*d := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [pow_mul,hj,hv]
  rw [ho] at hdvd
  obtain ⟨t,ht⟩ := hdvd
  have hj' : j=t*3 := by
    apply Nat.mul_right_cancel hd
    rw [ht]
    ring
  refine ⟨↑(g^t),(g^t).ne_zero,?_⟩
  have hv' : (g^t)^3=v := by rw [← pow_mul,← hj',hj]
  have he' := congrArg (fun x : Kˣ => (x : K)) hv'
  change (↑((g^t)^3) : K)=a/b at he'
  rw [Units.val_pow_eq_pow_val] at he'
  rw [he',div_mul_cancel₀ _ hb]

theorem cube_character_trichotomy (x a b : K)
    (hx : x^3=1) (ha : a^3=1) (hb : b^3=1)
    (ha1 : a≠1) (hb1 : b≠1) (hab : a≠b) : x=1 ∨ x=a ∨ x=b := by
  have aux (u : K) (hu : u^3=1) (hne : u≠1) : u^2+u+1=0 := by
    have h : (u-1)*(u^2+u+1)=0 := by linear_combination hu
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  by_cases h1 : x=1
  · exact Or.inl h1
  by_cases h2 : x=a
  · exact Or.inr (Or.inl h2)
  have diff (u : K) (hu : u^2+u+1=0) (hne : u≠a) : u+a+1=0 := by
    have h : (u-a)*(u+a+1)=0 := by linear_combination hu - aux a ha ha1
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have hxa := diff x (aux x hx h1) h2
  have hba := diff b (aux b hb hb1) (Ne.symm hab)
  exact Or.inr (Or.inr (by linear_combination hxa - hba))

theorem saturatedCertificate_three_reps [Fintype K] (n m d : ℕ) (hd : 0 < d)
    (hsize : Fintype.card K-1=3*d) (a b : K)
    (ha : a≠0) (hb : b≠0) (ha1 : a^d≠1) (hb1 : b^d≠1) (hab : a^d≠b^d)
    (c1 : saturatedCertificate n (1:K) m)
    (ca : saturatedCertificate n a m) (cb : saturatedCertificate n b m)
    (k : K) (hk : k≠0) : saturatedCertificate n k m := by
  have hc (u : K) (hu : u≠0) : (u^d)^3=1 := by
    rw [← pow_mul,mul_comm d,← hsize]
    exact FiniteField.pow_card_sub_one_eq_one u hu
  have move (u : K) (hu : u≠0) (he : k^d=u^d) (c : saturatedCertificate n u m) :
      saturatedCertificate n k m := by
    obtain ⟨s,hs,heq⟩ := equal_cube_character d hd hsize k u hk hu he
    exact saturatedCertificate_scale n u k s hs heq m c
  rcases cube_character_trichotomy _ _ _ (hc k hk) (hc a ha) (hc b hb) ha1 hb1 hab with h|h|h
  · exact move 1 one_ne_zero (h.trans (one_pow d).symm) c1
  · exact move a ha h ca
  · exact move b hb h cb

theorem saturatedCertificate_odd_cases [Fintype K] (n m : ℕ)
    (hn : n=7 ∨ n=9 ∨ n=11) (hcard : Fintype.card K=2^n)
    (c : saturatedCertificate n (1:K) m) (k : K) (hk : k≠0) :
    saturatedCertificate n k m := by
  have hex : ∃ t : ℕ, t*3=2*Fintype.card K-1 := by
    rw [hcard]
    rcases hn with rfl|rfl|rfl
    · exact ⟨85,by decide⟩
    · exact ⟨341,by decide⟩
    · exact ⟨1365,by decide⟩
  obtain ⟨t,ht⟩ := hex
  have hs : k=(k^t)^3*1 := by
    have hpos : 0 < Fintype.card K := Fintype.card_pos
    rw [mul_one,← pow_mul,ht,show 2*Fintype.card K-1=Fintype.card K+(Fintype.card K-1) by omega,
      pow_add,FiniteField.pow_card,FiniteField.pow_card_sub_one_eq_one k hk,mul_one]
  exact saturatedCertificate_scale n 1 k (k^t) (pow_ne_zero _ hk) hs m c

-- The two nonidentity characters of the release representatives are
-- distinguished by identities in the field itself.
theorem saturatedCertificate_character_pair [Fintype K] (n m d : ℕ) (hd : 0 < d)
    (hsize : Fintype.card K-1=3*d) (a b : K)
    (hp : (a^d)^2+a^d+1=0 ∧ a^d+b^d=1)
    (c1 : saturatedCertificate n (1:K) m)
    (ca : saturatedCertificate n a m) (cb : saturatedCertificate n b m)
    (k : K) (hk : k≠0) : saturatedCertificate n k m := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  obtain ⟨hu,hv⟩ := hp
  have h0 : a^d≠0 := by
    intro h
    rw [h] at hu
    simp at hu
  have h1 : a^d≠1 := by
    intro h
    rw [h] at hu
    apply (one_ne_zero : (1:K)≠0)
    linear_combination hu - h2
  have hb0 : b^d≠0 := by
    intro h
    rw [h,add_zero] at hv
    exact h1 hv
  have hb1 : b^d≠1 := by
    intro h
    rw [h] at hv
    exact h0 (add_right_cancel (hv.trans (zero_add _).symm))
  have hab : a^d≠b^d := by
    intro h
    rw [← h] at hv
    apply (one_ne_zero : (1:K)≠0)
    linear_combination a^d*h2 - hv
  exact saturatedCertificate_three_reps n m d hd hsize a b
    (fun h => h0 (by rw [h,zero_pow hd.ne'])) (fun h => hb0 (by rw [h,zero_pow hd.ne']))
    h1 hb1 hab c1 ca cb k hk

-- Release polynomials in the binary polynomial basis. Each reduction
-- exhibits its multiples of the modulus and of 2 for the kernel to check.

set_option maxHeartbeats 3000000 in
theorem release_characters_8 (x : K) (hp : x^8+x^4+x^3+x+1=0) :
    (x^85)^2+x^85+1=0 ∧ x^85+(x^2)^85=1 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have a10 : (x)^10=x^6+x^5+x^3+x^2 := by
    linear_combination (x^2)*hp + (-x^6-x^5-x^3-x^2)*h2
  have a21 : (x)^21=x^5+x^4+x^2+1 := by
    rw [show (21 : ℕ)=10*2+1 by decide,pow_add (x) (10*2) 1,pow_mul (x) 10 2,a10,pow_one]
    linear_combination (x^5+x^3+x+1)*hp + (x^12+x^10+x^9-x^5-2*x^4-x^3-x^2-x-1)*h2
  have a42 : (x)^42=x^6+x^5+x^2+x := by
    rw [show (42 : ℕ)=21*2 by decide,pow_mul (x) 21 2,a21]
    linear_combination (x^2+1)*hp + (x^9+x^7+x^4-x^3-x)*h2
  have a85 : (x)^85=x^7+x^5+x^4+x^3+x^2+1 := by
    rw [show (85 : ℕ)=42*2+1 by decide,pow_add (x) (42*2) 1,pow_mul (x) 42 2,a42,pow_one]
    linear_combination (x^5+x^3+x+1)*hp + (x^12+x^8-x^6-x^5-x^4-x^3-x^2-x-1)*h2
  have b85 : (x^2)^85=x^7+x^5+x^4+x^3+x^2 := by
    rw [← pow_mul,mul_comm 2 85,pow_mul,a85]
    linear_combination (x^6+x+1)*hp + (x^12+x^11+x^10+x^9+x^8+2*x^7+x^6+x^5-x)*h2
  rw [a85,b85]
  constructor
  · linear_combination (x^6+x+1)*hp + (x^12+x^11+x^10+x^9+x^8+3*x^7+x^6+2*x^5+x^4+x^3+x^2-x+1)*h2
  · linear_combination (x^7+x^5+x^4+x^3+x^2)*h2

set_option maxHeartbeats 3000000 in
theorem release_characters_10 (x : K) (hp : x^10+x^3+1=0) :
    (x^341)^2+x^341+1=0 ∧ x^341+(x+1)^341=1 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have a10 : (x)^10=x^3+1 := by
    linear_combination (1)*hp + (-x^3-1)*h2
  have a21 : (x)^21=x^7+x := by
    rw [show (21 : ℕ)=10*2+1 by decide,pow_add (x) (10*2) 1,pow_mul (x) 10 2,a10,pow_one]
    linear_combination (x^4)*h2
  have a42 : (x)^42=x^7+x^4+x^2 := by
    rw [show (42 : ℕ)=21*2 by decide,pow_mul (x) 21 2,a21]
    linear_combination (x^4)*hp + (x^8-x^7-x^4)*h2
  have a85 : (x)^85=x^9+x^8 := by
    rw [show (85 : ℕ)=42*2+1 by decide,pow_add (x) (42*2) 1,pow_mul (x) 42 2,a42,pow_one]
    linear_combination (x^5)*hp + (x^12+x^10-x^8+x^7)*h2
  have a170 : (x)^170=x^9+x^8+x^6+x^4+x := by
    rw [show (170 : ℕ)=85*2 by decide,pow_mul (x) 85 2,a85]
    linear_combination (x^8+x^6+x)*hp + (x^17-x^11-x^9-x^8-x^6-x^4-x)*h2
  have a341 : (x)^341=x^7+x^6+x^5+x^3+x^2+1 := by
    rw [show (341 : ℕ)=170*2+1 by decide,pow_add (x) (170*2) 1,pow_mul (x) 170 2,a170,pow_one]
    linear_combination (x^9+x^7+x^3+x^2+1)*hp + (x^18+x^16+x^15+x^14+x^13-x^12+2*x^11+x^8-x^7-x^5-x^3-x^2-1)*h2
  have b2 : (x+1)^2=x^2+1 := by
    linear_combination (x)*h2
  have b5 : (x+1)^5=x^5+x^4+x+1 := by
    rw [show (5 : ℕ)=2*2+1 by decide,pow_add (x+1) (2*2) 1,pow_mul (x+1) 2 2,b2,pow_one]
    linear_combination (x^3+x^2)*h2
  have b10 : (x+1)^10=x^8+x^3+x^2 := by
    rw [show (10 : ℕ)=5*2 by decide,pow_mul (x+1) 5 2,b5]
    linear_combination (1)*hp + (x^9+x^6+2*x^5+x^4-x^3+x)*h2
  have b21 : (x+1)^21=x^9+x^5+x^4+x^3+1 := by
    rw [show (21 : ℕ)=10*2+1 by decide,pow_add (x+1) (10*2) 1,pow_mul (x+1) 10 2,b10,pow_one]
    linear_combination (x^7+x^6+1)*hp + (x^12+2*x^11-x^9+x^6+x^5-x^3-1)*h2
  have b42 : (x+1)^42=x^6+x^4+x^3+x := by
    rw [show (42 : ℕ)=21*2 by decide,pow_mul (x+1) 21 2,b21]
    linear_combination (x^8+x+1)*hp + (x^14+x^13+x^12-x^11+2*x^9+x^8+x^7+x^5-x)*h2
  have b85 : (x+1)^85=x^9+x^8+x^7+x^5 := by
    rw [show (85 : ℕ)=42*2+1 by decide,pow_add (x+1) (42*2) 1,pow_mul (x+1) 42 2,b42,pow_one]
    linear_combination (x^3+x^2)*hp + (x^11+2*x^10+x^9+2*x^8+2*x^7+x^6+x^5+x^4)*h2
  have b170 : (x+1)^170=x^9+x^8+x^7+x^6+x^3+x+1 := by
    rw [show (170 : ℕ)=85*2 by decide,pow_mul (x+1) 85 2,b85]
    linear_combination (x^8+x^6+x^4+x+1)*hp + (x^17+x^16+x^15+x^14+x^13+x^12-x^11-x^9-x^8-x^7-x^6-x^4-x^3-x-1)*h2
  have b341 : (x+1)^341=x^7+x^6+x^5+x^3+x^2 := by
    rw [show (341 : ℕ)=170*2+1 by decide,pow_add (x+1) (170*2) 1,pow_mul (x+1) 170 2,b170,pow_one]
    linear_combination (x^9+x^8+x^7+x^6+x^5+x^4+x^3+x+1)*hp + (x^18+2*x^17+3*x^16+3*x^15+2*x^14+2*x^13+2*x^12+2*x^11+4*x^10+4*x^9+3*x^8+2*x^7+x^4+x^2+x)*h2
  rw [a341,b341]
  constructor
  · linear_combination (x^4+x^2+1)*hp + (x^13+x^12+x^11+x^10+2*x^9+2*x^8+2*x^7+2*x^6+2*x^5+x^3+x^2+1)*h2
  · linear_combination (x^7+x^6+x^5+x^3+x^2)*h2

set_option maxHeartbeats 3000000 in
theorem release_characters_12 (x : K) (hp : x^12+x^6+x^4+x+1=0) :
    (x^1365)^2+x^1365+1=0 ∧ x^1365+(x+1)^1365=1 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have a21 : (x)^21=x^10+x^5+x^4+x^3+x^2+x := by
    linear_combination (x^9+x^3+x)*hp + (-x^15-x^13-x^10-x^9-x^7-x^5-x^4-x^3-x^2-x)*h2
  have a42 : (x)^42=x^10+x^9+x^8+x^6+x^3+x+1 := by
    rw [show (42 : ℕ)=21*2 by decide,pow_mul (x) 21 2,a21]
    linear_combination (x^8+x^2+1)*hp + (x^15+x^13+x^11+2*x^7+x^6+2*x^5+x^4-x-1)*h2
  have a85 : (x)^85=x^10+x^9+x^8+x^6+x^4+x^2 := by
    rw [show (85 : ℕ)=42*2+1 by decide,pow_add (x) (42*2) 1,pow_mul (x) 42 2,a42,pow_one]
    linear_combination (x^9+x^7+x^5+x^3+x)*hp + (x^20+x^19+x^18+x^17+x^16+x^14+2*x^12+x^11+2*x^10-x^9-x^6)*h2
  have a170 : (x)^170=x^9+x^7+x^6+x^5+x^4+x^3+x^2+x+1 := by
    rw [show (170 : ℕ)=85*2 by decide,pow_mul (x) 85 2,a85]
    linear_combination (x^8+x^6+x^4+x^2+1)*hp + (x^19+x^18+x^17+x^16+x^15+x^14+x^13+x^12+x^11+x^10-x^9-x^7-x^6-x^5-x^4-x^3-x^2-x-1)*h2
  have a341 : (x)^341=x^8+x^7+x^5+x^4+x := by
    rw [show (341 : ℕ)=170*2+1 by decide,pow_add (x) (170*2) 1,pow_mul (x) 170 2,a170,pow_one]
    linear_combination (x^7+x^3)*hp + (x^17+x^16+x^15+2*x^14+2*x^13+3*x^12+3*x^11+4*x^10+3*x^9+3*x^8+2*x^7+3*x^6+2*x^5+x^4+x^3+x^2)*h2
  have a682 : (x)^682=x^8+x^6+x^5+x^4+x^3 := by
    rw [show (682 : ℕ)=341*2 by decide,pow_mul (x) 341 2,a341]
    linear_combination (x^4+x^2)*hp + (x^15+x^13+2*x^12+x^11+2*x^9-x^4-x^3)*h2
  have a1365 : (x)^1365=x^6+x^2+x := by
    rw [show (1365 : ℕ)=682*2+1 by decide,pow_add (x) (682*2) 1,pow_mul (x) 682 2,a682,pow_one]
    linear_combination (x^5+x)*hp + (x^15+x^14+x^13+2*x^12+x^11+2*x^10+x^9+x^8-x^6-x^5-x^2-x)*h2
  have b2 : (x+1)^2=x^2+1 := by
    linear_combination (x)*h2
  have b5 : (x+1)^5=x^5+x^4+x+1 := by
    rw [show (5 : ℕ)=2*2+1 by decide,pow_add (x+1) (2*2) 1,pow_mul (x+1) 2 2,b2,pow_one]
    linear_combination (x^3+x^2)*h2
  have b10 : (x+1)^10=x^10+x^8+x^2+1 := by
    rw [show (10 : ℕ)=5*2 by decide,pow_mul (x+1) 5 2,b5]
    linear_combination (x^9+x^6+2*x^5+x^4+x)*h2
  have b21 : (x+1)^21=x^11+x^8+x^6+x := by
    rw [show (21 : ℕ)=10*2+1 by decide,pow_add (x+1) (10*2) 1,pow_mul (x+1) 10 2,b10,pow_one]
    linear_combination (x^9+x^8+x^5+x^4+x^3+x^2+x+1)*hp + (x^19+x^18-x^15-x^14+x^11+x^10-x^9-x^8-x^7-2*x^6-x^5-x^4-x)*h2
  have b42 : (x+1)^42=x^11+x^10+x^8+x^4+x^3+x+1 := by
    rw [show (42 : ℕ)=21*2 by decide,pow_mul (x+1) 21 2,b21]
    linear_combination (x^10+x^2+1)*hp + (x^19+x^17+x^12-x^11-x^10+x^9-x^8+x^7-x^6-x^4-x^3-x-1)*h2
  have b85 : (x+1)^85=x^9+x^6+x^5+x^3+1 := by
    rw [show (85 : ℕ)=42*2+1 by decide,pow_add (x+1) (42*2) 1,pow_mul (x+1) 42 2,b42,pow_one]
    linear_combination (x^11+x^10+x^9+x^8+x)*hp + (x^22+x^21+x^20+2*x^19+x^18+x^16+2*x^15+2*x^14+2*x^13+4*x^12+3*x^11+x^10+x^9+2*x^8+x^7+x^6+2*x^5+3*x^4+x^3+x^2+x)*h2
  have b170 : (x+1)^170=x^7+1 := by
    rw [show (170 : ℕ)=85*2 by decide,pow_mul (x+1) 85 2,b85]
    linear_combination (x^6)*hp + (x^15+x^14+x^12+x^11+2*x^9+x^8-x^7+x^6+x^5+x^3)*h2
  have b341 : (x+1)^341=x^9+x^8+x^7+x^6+x^4+x^2+x+1 := by
    rw [show (341 : ℕ)=170*2+1 by decide,pow_add (x+1) (170*2) 1,pow_mul (x+1) 170 2,b170,pow_one]
    linear_combination (x^3+x^2)*hp + (-x^9-x^6-x^4-x^3-x^2)*h2
  have b682 : (x+1)^682=x^8+x^7+x^5+x^3+1 := by
    rw [show (682 : ℕ)=341*2 by decide,pow_mul (x+1) 341 2,b341]
    linear_combination (x^6+x^4+x^2)*hp + (x^17+x^16+2*x^15+x^14+2*x^13+x^12+2*x^11+2*x^10+3*x^9+2*x^8+x^7+x^6+x^4+x^2+x)*h2
  have b1365 : (x+1)^1365=x^6+x^2+x+1 := by
    rw [show (1365 : ℕ)=682*2+1 by decide,pow_add (x+1) (682*2) 1,pow_mul (x+1) 682 2,b682,pow_one]
    linear_combination (x^5+x^4+x^3+x^2)*hp + (x^16+x^15+x^14+2*x^13+2*x^12+2*x^11+x^10+x^9+2*x^8+x^7-x^2)*h2
  rw [a1365,b1365]
  constructor
  · linear_combination (1)*hp + (x^8+x^7+x^3+x^2)*h2
  · linear_combination (x^6+x^2+x)*h2

theorem saturatedCertificate_release_8 [Fintype K] (m : ℕ)
    (hcard : Fintype.card K=2^8) (x : K) (hp : x^8+x^4+x^3+x+1=0)
    (c1 : saturatedCertificate 8 (1:K) m)
    (ca : saturatedCertificate 8 x m) (cb : saturatedCertificate 8 (x^2) m)
    (k : K) (hk : k≠0) : saturatedCertificate 8 k m :=
  saturatedCertificate_character_pair 8 m 85 (by decide)
    (by rw [hcard]; decide) x (x^2) (release_characters_8 x hp) c1 ca cb k hk

theorem saturatedCertificate_release_10 [Fintype K] (m : ℕ)
    (hcard : Fintype.card K=2^10) (x : K) (hp : x^10+x^3+1=0)
    (c1 : saturatedCertificate 10 (1:K) m)
    (ca : saturatedCertificate 10 x m) (cb : saturatedCertificate 10 (x+1) m)
    (k : K) (hk : k≠0) : saturatedCertificate 10 k m :=
  saturatedCertificate_character_pair 10 m 341 (by decide)
    (by rw [hcard]; decide) x (x+1) (release_characters_10 x hp) c1 ca cb k hk

theorem saturatedCertificate_release_12 [Fintype K] (m : ℕ)
    (hcard : Fintype.card K=2^12) (x : K) (hp : x^12+x^6+x^4+x+1=0)
    (c1 : saturatedCertificate 12 (1:K) m)
    (ca : saturatedCertificate 12 x m) (cb : saturatedCertificate 12 (x+1) m)
    (k : K) (hk : k≠0) : saturatedCertificate 12 k m :=
  saturatedCertificate_character_pair 12 m 1365 (by decide)
    (by rw [hcard]; decide) x (x+1) (release_characters_12 x hp) c1 ca cb k hk

-- One packed row of u vᵀ + v uᵀ. Bit j is the coefficient of
-- e_i ∧ e_j over F₂. Both orders are checked, including the zero diagonal.
def binaryWedgeRow (i u v : ℕ) : ℕ :=
  (if u.testBit i then v else 0) ^^^ (if v.testBit i then u else 0)

theorem binaryWedgeRow_bit (i j u v : ℕ) :
    (binaryWedgeRow i u v).testBit j =
      ((u.testBit i && v.testBit j) ^^ (v.testBit i && u.testBit j)) := by
  cases hu : u.testBit i <;> cases hv : v.testBit i <;>
    simp [binaryWedgeRow,hu,hv,Nat.testBit_xor]

theorem binaryWedgeRow_fold (rows : List (ℕ × ℕ × ℕ)) (i j s : ℕ) :
    (rows.foldl (fun a r => a ^^^ binaryWedgeRow i r.1 r.2.1) s).testBit j =
      rows.foldl (fun b r => b ^^
        ((r.1.testBit i && r.2.1.testBit j) ^^ (r.2.1.testBit i && r.1.testBit j)))
        (s.testBit j) := by
  induction rows generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_xor,binaryWedgeRow_bit]

def packedRelationCheck (m : ℕ) (rows : List (ℕ × ℕ × ℕ)) : Bool :=
  (rows.all (fun r => 0 < r.1 && r.1 < 2^m && 0 < r.2.1 && r.2.1 < 2^m &&
    r.1 != r.2.1 && r.2.2 < 2) &&
  (rows.foldl (fun s r => s ^^^ r.2.2) 0 == 1)) &&
  (List.range m).all (fun i =>
    rows.foldl (fun s r => s ^^^ binaryWedgeRow i r.1 r.2.1) 0 == 0)

theorem packedRelationCheck_sound (m : ℕ) (rows : List (ℕ × ℕ × ℕ))
    (h : packedRelationCheck m rows=true) :
    rows.foldl (fun s r => s ^^^ r.2.2) 0=1 ∧
    ∀ i < m, ∀ j : ℕ, rows.foldl (fun b r => b ^^
      ((r.1.testBit i && r.2.1.testBit j) ^^ (r.2.1.testBit i && r.1.testBit j)))
      false=false := by
  simp only [packedRelationCheck,Bool.and_eq_true,List.all_eq_true,
    List.mem_range,beq_iff_eq] at h
  refine ⟨h.1.2,?_⟩
  intro i hi j
  have hb := congrArg (fun z : ℕ => z.testBit j) (h.2 i hi)
  simpa only [binaryWedgeRow_fold,Nat.zero_testBit] using hb

-- Data below are selected from the archived bases plus their extra probe.
-- The finite replay checks each triple against the archived directions and
-- the recomputed sign. The Lean kernel checks every displayed relation.

def releaseRows_7_1 : List (ℕ × ℕ × ℕ) :=
  [(128,2048,0),(128,4096,0),(256,512,0),(256,2048,0),(256,4096,0),
   (1024,2048,0),(7432,2115,0),(264,4163,0),(6153,224,0),(137,352,0),
   (6411,246,1),(4619,374,0),(1291,1142,0),(5771,118,1),(6414,211,1),
   (4878,339,0),(5390,1107,0),(7182,2131,1),(5134,4179,0),(3726,83,1),
   (15,34,0),(1551,290,1),(2063,1058,1),(2959,34,1),(25,107,0),
   (1433,363,1)]

set_option maxHeartbeats 3000000 in
theorem releaseRelation_7_1 : packedRelationCheck 13 releaseRows_7_1=true := by
  decide +kernel

def releaseRows_8_1 : List (ℕ × ℕ × ℕ) :=
  [(256,512,0),(256,4096,0),(256,8192,0),(512,2048,0),(512,8192,0),
   (1024,16384,0),(2048,4096,0),(2048,8192,0),(2048,16384,0),(4096,16384,0),
   (1,188,0),(16385,700,0),(10242,437,1),(10242,693,1),(16898,1205,0),
   (4098,2229,1),(4866,4277,0),(23042,8373,1),(4,248,0),(28932,1272,0),
   (27652,8440,1),(7684,248,0),(6,16,0),(9734,272,1),(26630,528,1),
   (20998,1040,1),(6150,8208,0),(24326,16,0),(11,85,0),(23307,16469,1),
   (26636,469,1),(12300,213,0),(13,39,0),(22541,551,1)]

set_option maxHeartbeats 3000000 in
theorem releaseRelation_8_1 : packedRelationCheck 15 releaseRows_8_1=true := by
  decide +kernel

def releaseRows_8_2 : List (ℕ × ℕ × ℕ) :=
  [(256,2048,0),(256,4096,0),(256,8192,0),(512,16384,0),(1024,2048,0),
   (1024,4096,0),(1024,8192,0),(2048,16384,0),(4096,16384,0),(8192,16384,0),
   (1,42,0),(12801,298,0),(25345,2090,0),(18945,4138,0),(13057,8234,1),
   (18945,16426,0),(5,40,0),(20229,552,0),(9,180,0),(4873,8372,1),
   (2569,16564,0),(9225,180,0),(10,181,0),(14346,1205,1),(24842,16565,1),
   (25610,181,0),(18699,464,1),(14603,720,1),(12555,2256,0),(27659,208,0),
   (12,243,0),(11532,755,1)]

set_option maxHeartbeats 3000000 in
theorem releaseRelation_8_2 : packedRelationCheck 15 releaseRows_8_2=true := by
  decide +kernel

def releaseRows_8_4 : List (ℕ × ℕ × ℕ) :=
  [(256,512,0),(256,1024,0),(256,2048,0),(256,4096,0),(512,2048,0),
   (512,4096,0),(512,16384,0),(1024,8192,0),(2048,4096,0),(2048,8192,0),
   (4096,8192,0),(4096,16384,0),(8192,16384,0),(1,40,0),(27649,296,1),
   (26625,552,1),(24833,4136,1),(24582,712,1),(21766,200,0),(15626,1078,1),
   (27914,8246,0),(11,225,0),(267,737,0),(18699,1249,0),(11275,4321,1),
   (29707,8417,0),(9483,16609,0),(12,21,0),(20492,533,1)]

set_option maxHeartbeats 3000000 in
theorem releaseRelation_8_4 : packedRelationCheck 15 releaseRows_8_4=true := by
  decide +kernel

def releaseRows_9_1 : List (ℕ × ℕ × ℕ) :=
  [(512,1024,0),(512,2048,0),(512,32768,0),(1024,2048,0),(1024,4096,0),
   (1024,16384,0),(1024,32768,0),(2048,32768,0),(4096,8192,0),(8192,16384,0),
   (8192,65536,0),(16384,65536,0),(32768,65536,0),(2,233,0),(1026,8425,0),
   (14338,65769,1),(108034,233,1),(4,218,0),(104452,1242,1),(16388,2266,1),
   (5124,4314,1),(89092,8410,1),(5636,218,1),(123910,771,0),(57350,1283,0),
   (34310,33027,0),(4102,259,1),(11,470,0),(19467,8662,0),(116235,16854,0),
   (68619,66006,1),(92173,758,1),(123405,4342,1),(57357,8438,1),(10765,33014,1),
   (21518,1280,0),(45582,4352,0),(57358,65792,1),(51214,256,1),(16,493,0),
   (121360,16877,0)]

set_option maxHeartbeats 3000000 in
theorem releaseRelation_9_1 : packedRelationCheck 17 releaseRows_9_1=true := by
  decide +kernel

def releaseRows_10_1 : List (ℕ × ℕ × ℕ) :=
  [(1024,4096,0),(1024,16384,0),(1024,32768,0),(2048,16384,0),(2048,65536,0),
   (4096,8192,0),(4096,32768,0),(4096,65536,0),(4096,262144,0),(8192,16384,0),
   (8192,32768,0),(8192,65536,0),(8192,131072,0),(16384,32768,0),(16384,65536,0),
   (16384,131072,0),(16384,262144,0),(32768,65536,0),(32768,131072,0),(65536,131072,0),
   (65536,262144,0),(143361,1260,0),(21505,2284,0),(169985,16620,0),(265217,131308,0),
   (5,619,0),(82949,1643,1),(299013,2667,0),(303109,4715,0),(69637,17003,1),
   (253957,33387,0),(259077,66155,0),(205829,131691,0),(446469,262763,0),(321541,619,0),
   (81926,1882,1),(28678,2906,0),(307206,4954,0),(254982,9050,0),(221190,33626,0),
   (184326,263002,0),(73735,4946,0),(98311,17234,0),(37895,33618,1),(78855,66386,1),
   (508935,131922,1),(69639,262994,1),(11,609,0),(380939,2657,0),(155659,131681,0),
   (449547,609,0),(13,982,0),(431117,3030,1),(295949,17366,1),(450573,982,0),
   (14,822,0),(323598,2870,0)]

set_option maxHeartbeats 3000000 in
theorem releaseRelation_10_1 : packedRelationCheck 19 releaseRows_10_1=true := by
  decide +kernel

def releaseRows_10_2 : List (ℕ × ℕ × ℕ) :=
  [(1024,2048,0),(1024,8192,0),(1024,16384,0),(1024,32768,0),(1024,65536,0),
   (1024,131072,0),(1024,262144,0),(2048,8192,0),(2048,16384,0),(2048,32768,0),
   (2048,65536,0),(4096,16384,0),(4096,65536,0),(4096,131072,0),(8192,16384,0),
   (8192,32768,0),(8192,131072,0),(16384,32768,0),(16384,131072,0),(32768,65536,0),
   (65536,131072,0),(65536,262144,0),(131072,262144,0),(163841,2182,1),(479233,4230,1),
   (325633,8326,1),(204801,16518,0),(1,65670,0),(210945,131206,1),(51201,262278,0),
   (72705,134,0),(2,44,0),(2,1068,0),(38914,8236,0),(356354,16428,1),
   (45058,65580,0),(87042,44,0),(4,843,0),(376836,1867,1),(81924,2891,1),
   (376836,4939,1),(317444,9035,0),(167940,17227,0),(223236,66379,0),(430084,131915,1),
   (157700,262987,0),(349188,843,0),(5,386,0),(348165,8578,1),(249861,16770,0),
   (393221,65922,0),(333829,131458,0),(45061,262530,0),(296967,5027,1),(133127,9123,0),
   (149511,17315,0),(54279,33699,1),(333831,263075,1),(122887,931,0),(8,694,0),
   (442376,2742,0),(241672,4790,1),(108552,8886,0),(430088,17078,1),(483336,66230,0),
   (409609,1079,1),(337929,2103,1),(10249,16439,1),(493577,32823,1),(28681,65591,0),
   (358409,262199,1),(268298,4161,0),(235530,8257,1),(112650,16449,0),(122890,65601,0),
   (380938,262209,1),(508938,65,0),(12,22,0),(321548,1046,1)]

set_option maxHeartbeats 3000000 in
theorem releaseRelation_10_2 : packedRelationCheck 19 releaseRows_10_2=true := by
  decide +kernel

def releaseRows_10_3 : List (ℕ × ℕ × ℕ) :=
  [(1024,2048,0),(1024,32768,0),(2048,8192,0),(2048,16384,0),(4096,8192,0),
   (4096,16384,0),(4096,32768,0),(4096,131072,0),(8192,131072,0),(8192,262144,0),
   (16384,65536,0),(16384,131072,0),(16384,262144,0),(32768,65536,0),(1,106,0),
   (1,65642,0),(176129,262250,0),(215041,106,0),(5,1001,0),(396293,3049,1),
   (303109,9193,0),(117765,66537,0),(100357,263145,0),(20485,1001,0),(396295,1265,1),
   (33799,4337,0),(313351,65777,0),(73735,131313,1),(284685,1990,0),(40973,9158,0),
   (421901,17350,1),(106509,33734,0),(229389,132038,1),(441357,966,0),(432142,4228,0),
   (251918,8324,0),(256014,32900,1),(454670,65668,0),(49166,131204,1),(81934,262276,0),
   (17,98,0),(380945,1122,0),(196625,4194,1),(59409,131170,0),(323601,262242,1),
   (326673,98,0),(399378,1796,0),(167954,2820,0),(436242,4868,0),(389138,8964,1),
   (321554,17156,0),(466962,66308,1),(518162,262916,0),(482322,772,0),(20,169,0),
   (398356,2217,0)]

set_option maxHeartbeats 3000000 in
theorem releaseRelation_10_3 : packedRelationCheck 19 releaseRows_10_3=true := by
  decide +kernel

def releaseRows_11_1 : List (ℕ × ℕ × ℕ) :=
  [(2048,4096,0),(2048,8192,0),(2048,65536,0),(2048,131072,0),(2048,262144,0),
   (2048,1048576,0),(4096,8192,0),(4096,16384,0),(4096,65536,0),(4096,131072,0),
   (4096,262144,0),(4096,524288,0),(8192,32768,0),(8192,65536,0),(8192,131072,0),
   (8192,524288,0),(16384,32768,0),(16384,65536,0),(16384,131072,0),(16384,1048576,0),
   (32768,131072,0),(32768,262144,0),(32768,1048576,0),(65536,131072,0),(65536,262144,0),
   (65536,1048576,0),(131072,262144,0),(131072,524288,0),(262144,524288,0),(262144,1048576,0),
   (524288,1048576,0),(536579,2972,1),(1798147,5020,0),(573443,66460,1),(1159171,263068,1),
   (4,419,0),(65540,2467,1),(1720324,4515,0),(1304580,8611,1),(4,65955,1),
   (1851396,262563,0),(1105925,9048,1),(876549,17240,0),(1943557,33624,1),(616453,131928,0),
   (57349,1049432,1),(454661,856,1),(7,217,0),(1146887,2265,0),(49159,4313,1),
   (417799,8409,1),(528391,131289,1),(124935,217,1),(626696,17874,1),(1411080,34258,0),
   (1017864,132562,1),(1511432,1050066,1),(10,519,0),(1507338,2567,0),(153610,8711,1),
   (1409034,131591,0),(299018,1049095,0),(1318922,519,1),(13,1205,0),(1087501,3253,0),
   (1185805,5301,0),(382989,9397,1),(1196045,66741,0),(1806349,132277,0),(1542157,525493,0),
   (1630221,1205,1),(16,1165,0),(16,3213,1),(1228816,5261,1),(1499152,9357,0),
   (483344,17549,1),(1114128,33933,0),(544784,132237,1),(1204240,263309,0),(1454096,525453,1),
   (1777680,1049741,0),(17,874,0),(1378321,9066,1)]

set_option maxHeartbeats 3000000 in
theorem releaseRelation_11_1 : packedRelationCheck 21 releaseRows_11_1=true := by
  decide +kernel

def releaseRows_12_1 : List (ℕ × ℕ × ℕ) :=
  [(4096,8192,0),(4096,32768,0),(4096,65536,0),(4096,131072,0),(8192,65536,0),
   (8192,524288,0),(16384,131072,0),(16384,524288,0),(16384,1048576,0),(16384,4194304,0),
   (32768,131072,0),(32768,1048576,0),(32768,2097152,0),(32768,4194304,0),(65536,131072,0),
   (65536,1048576,0),(131072,262144,0),(131072,524288,0),(131072,1048576,0),(131072,2097152,0),
   (262144,1048576,0),(1048576,2097152,0),(1048576,4194304,0),(2097152,4194304,0),(2490369,4166,0),
   (2686977,8262,0),(4009985,16454,0),(2043905,65606,0),(1966081,1048646,0),(1753089,2097222,0),
   (1,4194374,0),(4194305,70,0),(5038083,68753,1),(2842627,265361,0),(6029315,527505,0),
   (1871875,3217,0),(5,2603,0),(2019333,18987,0),(2768901,133675,0),(2265093,264747,1),
   (6344709,526891,0),(6881285,1051179,1),(4022280,10834,1),(1040392,19026,1),(6160392,264786,0),
   (7880712,1051218,1),(8118280,2099794,1),(5169160,4196946,1),(10,503,0),(5103626,4599,1),
   (6062090,8695,0),(6307850,16887,1),(4956170,33271,0),(6537226,66039,0),(5513226,262647,0),
   (4816906,1049079,0),(794634,2097655,0),(3670026,4194807,1),(12,1280,0),(2744332,9472,1),
   (7995404,17664,0),(3285004,66816,1),(475148,263424,1),(1753100,525568,0),(3014668,2098432,1),
   (4931596,4195584,0),(13,1969,0),(2924557,6065,0),(7315469,10161,0),(475149,133041,1),
   (4210701,526257,0),(851981,1050545,0),(6348813,2099121,1),(4726797,4196273,0),(14,4006,0),
   (868366,8102,0),(3956750,20390,0),(2334734,36774,1),(4866062,2101158,0),(1097742,4198310,0),
   (17,2218,0),(4636689,10410,1),(7028753,67754,1),(3645457,526506,0),(7643153,4196522,1),
   (5279761,2218,0),(4497426,7690,0),(73746,19978,0),(8167442,36362,1),(1343506,134666,1),
   (1703954,265738,0),(6602770,527882,1),(7512082,1052170,1),(5165074,3594,0),(19,1647,0),
   (3719187,9839,0)]

set_option maxHeartbeats 3000000 in
theorem releaseRelation_12_1 : packedRelationCheck 23 releaseRows_12_1=true := by
  decide +kernel

def releaseRows_12_2 : List (ℕ × ℕ × ℕ) :=
  [(4096,8192,0),(4096,32768,0),(4096,524288,0),(4096,1048576,0),(4096,4194304,0),
   (8192,16384,0),(8192,32768,0),(8192,131072,0),(8192,262144,0),(8192,524288,0),
   (8192,1048576,0),(8192,2097152,0),(16384,1048576,0),(16384,4194304,0),(32768,65536,0),
   (32768,262144,0),(32768,524288,0),(65536,131072,0),(65536,4194304,0),(131072,262144,0),
   (131072,524288,0),(131072,4194304,0),(262144,524288,0),(262144,1048576,0),(262144,2097152,0),
   (262144,4194304,0),(524288,1048576,0),(524288,4194304,0),(1048576,4194304,0),(1,294,0),
   (2293761,4390,1),(4308993,8486,0),(7933953,65830,1),(315393,262438,1),(4788225,1048870,0),
   (1,4194598,0),(1777665,294,0),(3149828,526059,1),(2293764,1050347,1),(6455300,4196075,1),
   (3973124,1771,0),(8339461,11737,1),(3932165,19929,0),(253957,36313,1),(5816325,527833,1),
   (4276229,2100697,0),(364549,3545,0),(2756617,65588,1),(4423689,131124,1),(5853193,262196,1),
   (5885961,1048628,1),(4636681,2097204,1),(5984265,4194356,1),(2834443,10128,0),(4931595,34704,0),
   (1875979,67472,1),(8364043,133008,0),(3801099,1050512,0),(4448267,2099088,0),(4055051,4196240,1),
   (1798155,1936,0),(5246989,7173,0),(2461709,68613,0),(6590477,134149,0),(2441229,265221,1),
   (3280909,1051653,1),(2822157,2100229,0),(802829,4197381,0),(7086093,3077,0),(6004750,19062,1),
   (6537230,35446,1),(4890638,526966,0),(6504462,1051254,1),(15,385,0),(2117647,4481,1),
   (2699279,8577,0),(3145743,16769,0),(1867791,33153,0),(5816335,131457,1),(3747855,524673,1),
   (4751375,1048961,0),(7454735,2097537,1),(5611535,4194689,1),(6098961,4513,1),(4792337,16801,0),
   (2007057,33185,0),(339985,65953,1),(4657169,262561,0),(6238225,2097569,1),(2326545,4194721,0),
   (5357585,417,0),(18,1957,0),(49170,6053,1)]

set_option maxHeartbeats 3000000 in
theorem releaseRelation_12_2 : packedRelationCheck 23 releaseRows_12_2=true := by
  decide +kernel

def releaseRows_12_3 : List (ℕ × ℕ × ℕ) :=
  [(4096,16384,0),(4096,32768,0),(4096,131072,0),(4096,524288,0),(4096,1048576,0),
   (4096,4194304,0),(8192,16384,0),(8192,32768,0),(8192,65536,0),(8192,262144,0),
   (8192,524288,0),(8192,1048576,0),(8192,2097152,0),(8192,4194304,0),(16384,65536,0),
   (16384,2097152,0),(16384,4194304,0),(32768,65536,0),(32768,131072,0),(32768,262144,0),
   (32768,524288,0),(32768,1048576,0),(32768,2097152,0),(65536,131072,0),(65536,262144,0),
   (65536,1048576,0),(65536,2097152,0),(65536,4194304,0),(131072,524288,0),(131072,2097152,0),
   (262144,524288,0),(262144,1048576,0),(262144,2097152,0),(262144,4194304,0),(524288,1048576,0),
   (524288,2097152,0),(1048576,2097152,0),(6946817,4448,0),(3825665,8544,0),(4468737,16736,1),
   (581633,131424,0),(7512065,1048928,0),(4194305,2097504,0),(5103618,6285,0),(6250498,18573,0),
   (4612098,34957,1),(6520834,264333,0),(7700482,526477,0),(2031618,1050765,1),(4669442,4196493,0),
   (3862530,2189,0),(2039813,6130,0),(253957,10226,1),(4317189,18418,0),(4341765,34802,1),
   (1589253,133106,1),(1638405,1050610,0),(6,2499,0),(7839750,18883,0),(3514374,4196803,1),
   (3993606,2499,0),(7213063,7648,0),(7028743,11744,0),(2392071,134624,0),(5193735,1052128,1),
   (12,3201,0),(2895884,7297,0),(2822156,19585,1),(6782988,35969,1),(4816908,68737,1),
   (7569420,134273,1),(2752524,527489,1),(7778316,1051777,1),(4304908,2100353,1),(7835660,4197505,0),
   (13,2996,0),(5160973,11188,1),(4653069,35764,1),(4456461,68532,0),(1114125,265140,1),
   (6848525,1051572,0),(1490957,4197300,0),(3973133,2996,0),(14,1488,0),(4227086,1050064,0),
   (16,323,0),(495632,4419,1),(7929872,8515,1),(1642512,16707,0),(5705744,65859,1),
   (8134672,131395,1),(4325392,262467,1),(5578768,1048899,1),(6357008,2097475,1),(5914640,323,0),
   (5750801,6411,1),(6836241,10507,1),(4849681,18699,0),(3543057,67851,0),(1966097,133387,0),
   (4636689,264459,1),(1146897,1050891,1),(4767761,2099467,1),(1769489,4196619,1),(499729,2315,0),
   (18,2479,0),(4227090,35247,0)]

set_option maxHeartbeats 3000000 in
theorem releaseRelation_12_3 : packedRelationCheck 23 releaseRows_12_3=true := by
  decide +kernel

-- Section 6. Interpret a packed word in any binary coordinate system.
-- Only the first m coordinates of b are used. Injectivity is unnecessary
-- for transporting the zero relation.
section PackedDirections

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

def unpackDirection (b : ℕ → V) (u : ℕ) : ℕ → V
  | 0 => 0
  | m+1 => unpackDirection b u m + if u.testBit m then b m else 0

theorem unpackDirection_zero (b : ℕ → V) (m : ℕ) : unpackDirection b 0 m=0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [unpackDirection,ih]

theorem unpackDirection_xor (b : ℕ → V) (u v m : ℕ) :
    unpackDirection b (u ^^^ v) m=unpackDirection b u m+unpackDirection b v m := by
  induction m with
  | zero => simp [unpackDirection]
  | succ m ih =>
    have hd : b m+b m=0 := by
      simpa only [two_smul] using ZModModule.char_nsmul_eq_zero 2 (b m)
    have h : (if (u.testBit m ^^ v.testBit m) then b m else 0) =
        (if u.testBit m then b m else 0)+(if v.testBit m then b m else 0) := by
      cases u.testBit m <;> cases v.testBit m <;> simp [hd]
    simp only [unpackDirection,ih,Nat.testBit_xor,h]
    abel

theorem wedgePair_add_left (u v w : V) :
    wedgePair (u+v) w=wedgePair u w+wedgePair v w := by
  have he (x : V) : Function.update ![u,w] (0 : Fin 2) x= ![x,w] := by
    funext i
    fin_cases i <;> simp
  have hx := (exteriorPower.ιMulti (ZMod 2) 2).map_update_add ![u,w] 0 u v
  rw [he,he,he] at hx
  exact hx

theorem wedgePair_add_right (u v w : V) :
    wedgePair u (v+w)=wedgePair u v+wedgePair u w := by
  have he (x : V) : Function.update ![u,v] (1 : Fin 2) x= ![u,x] := by
    funext i
    fin_cases i <;> simp
  have hx := (exteriorPower.ιMulti (ZMod 2) 2).map_update_add ![u,v] 1 v w
  rw [he,he,he] at hx
  exact hx

theorem wedgePair_diag (u : V) : wedgePair u u=0 :=
  (exteriorPower.ιMulti (ZMod 2) 2).map_eq_zero_of_eq ![u,u]
    (i:=0) (j:=1) rfl (by decide)

theorem wedgePair_right_zero (u : V) : wedgePair u 0=0 :=
  (exteriorPower.ιMulti (ZMod 2) 2).map_coord_zero (m := ![u,0]) 1 rfl

theorem wedgePair_swap (u v : V) : wedgePair u v=wedgePair v u := by
  have hh := wedgePair_diag (u+v)
  rw [wedgePair_add_left,wedgePair_add_right,wedgePair_add_right,
    wedgePair_diag,wedgePair_diag,zero_add,add_zero] at hh
  have hd : wedgePair v u+wedgePair v u=0 := by
    simpa only [two_smul] using ZModModule.char_nsmul_eq_zero 2 (wedgePair v u)
  exact add_right_cancel (hh.trans hd.symm)

-- Appending coordinate m adds exactly the cross terms in row m.
theorem unpackDirection_wedge_step (b : ℕ → V) (m u v : ℕ) :
    wedgePair (unpackDirection b u (m+1)) (unpackDirection b v (m+1)) =
      wedgePair (unpackDirection b u m) (unpackDirection b v m) +
      wedgePair (b m) (unpackDirection b (binaryWedgeRow m u v) m) := by
  unfold binaryWedgeRow
  rw [unpackDirection_xor]
  cases hu : u.testBit m <;> cases hv : v.testBit m <;>
    simp [unpackDirection,hu,hv,
      unpackDirection_zero,add_zero,zero_add,wedgePair_add_left,wedgePair_add_right,
      wedgePair_diag,wedgePair_right_zero,wedgePair_swap (unpackDirection b u m) (b m)] <;>
    abel

set_option maxHeartbeats 900000 in
theorem packed_wedge_sum_step (b : ℕ → V) (m : ℕ) (rows : List (ℕ × ℕ × ℕ)) (s : ℕ) :
    (rows.map (fun r => wedgePair (unpackDirection b r.1 (m+1))
        (unpackDirection b r.2.1 (m+1)))).sum + wedgePair (b m) (unpackDirection b s m) =
    (rows.map (fun r => wedgePair (unpackDirection b r.1 m)
        (unpackDirection b r.2.1 m))).sum +
      wedgePair (b m) (unpackDirection b
        (rows.foldl (fun a r => a ^^^ binaryWedgeRow m r.1 r.2.1) s) m) := by
  induction rows generalizing s with
  | nil => rfl
  | cons r rs ih =>
    have hx := ih (s ^^^ binaryWedgeRow m r.1 r.2.1)
    rw [unpackDirection_xor b s,wedgePair_add_right] at hx
    simp only [List.map_cons,List.sum_cons,List.foldl_cons]
    rw [unpackDirection_wedge_step]
    have shuffle (a c y d z t : ExteriorAlgebra.exteriorPower (ZMod 2) 2 V)
        (he : y+(d+c)=z+t) : a+c+y+d=a+z+t := by
      rw [add_assoc a z,← he]
      abel
    exact shuffle _ _ _ _ _ _ hx

theorem packed_wedge_sum_zero (b : ℕ → V) (m : ℕ) (rows : List (ℕ × ℕ × ℕ))
    (h : ∀ i < m, rows.foldl (fun a r => a ^^^ binaryWedgeRow i r.1 r.2.1) 0=0) :
    (rows.map (fun r => wedgePair (unpackDirection b r.1 m)
      (unpackDirection b r.2.1 m))).sum=0 := by
  induction m with
  | zero =>
    clear h
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      simpa only [List.map_cons,List.sum_cons,unpackDirection,wedgePair_diag,zero_add] using ih
  | succ m ih =>
    have hx := packed_wedge_sum_step b m rows 0
    rw [h m (by omega),ih (fun i hi => h i (by omega))] at hx
    exact add_right_cancel hx

theorem packedRelationCheck_wedge (b : ℕ → V) (m : ℕ) (rows : List (ℕ × ℕ × ℕ))
    (h : packedRelationCheck m rows=true) :
    (rows.map (fun r => wedgePair (unpackDirection b r.1 m)
      (unpackDirection b r.2.1 m))).sum=0 := by
  apply packed_wedge_sum_zero
  simp only [packedRelationCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  exact h.2

end PackedDirections

-- Interpret the low bit of a sign as a scalar in the ambient field.
def packedParity (K : Type*) [Field K] (s : ℕ) : K :=
  if s.testBit 0 then 1 else 0

theorem packedParity_xor (u v : ℕ) :
    packedParity K (u ^^^ v)=packedParity K u+packedParity K v := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  unfold packedParity
  rw [Nat.testBit_xor]
  cases u.testBit 0 <;> cases v.testBit 0 <;> simp [one_add_one_eq_two,h2]

theorem packedRelationCheck_obstruction {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (b : ℕ → V) (m : ℕ) (rows : List (ℕ × ℕ × ℕ))
    (h : packedRelationCheck m rows=true)
    (Q : V → K) (hb : ∀ z, bit (Q z))
    (hq : ∀ u v z, secondDifference Q u v z=secondDifference Q u v 0)
    (he : ∀ r ∈ rows, secondDifference Q (unpackDirection b r.1 m)
      (unpackDirection b r.2.1 m) 0=packedParity K r.2.2) : False := by
  let ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  obtain ⟨g,hg⟩ := quadratic_wedge_representation ι Q hb hq
  let w (r : ℕ × ℕ × ℕ) := wedgePair (unpackDirection b r.1 m) (unpackDirection b r.2.1 m)
  have hw : (rows.map w).sum=0 := packedRelationCheck_wedge b m rows h
  have haux (rs : List (ℕ × ℕ × ℕ)) (s : ℕ)
      (hr : ∀ r ∈ rs, ι (g (w r))=packedParity K r.2.2) :
      ι (g (rs.map w).sum)+packedParity K s=
        packedParity K (rs.foldl (fun a r => a ^^^ r.2.2) s) := by
    induction rs generalizing s with
    | nil => simp
    | cons r rs ih =>
      have ht := ih (s ^^^ r.2.2) (fun x hx => hr x (List.mem_cons_of_mem _ hx))
      rw [List.map_cons,List.sum_cons,map_add,map_add,hr r List.mem_cons_self,
        List.foldl_cons,← ht,packedParity_xor]
      abel
  have hval := haux rows 0 (by
    intro r hr
    exact (congrFun (congrFun hg (unpackDirection b r.1 m))
      (unpackDirection b r.2.1 m)).trans (he r hr))
  rw [hw,map_zero,map_zero,zero_add,(packedRelationCheck_sound m rows h).1] at hval
  have hz : packedParity K 0=0 := by simp [packedParity]
  have ho : packedParity K 1=1 := by
    unfold packedParity
    rw [if_pos (by decide)]
  exact zero_ne_one (hz.symm.trans (hval.trans ho))

-- Any two quadratic candidates fitting a generating family must give
-- the same second differences on every saturated pair.
theorem quadratic_agreement_span {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (S T : V → V → Prop) (hspan : wedgeSpan T ≤ wedgeSpan S)
    (P Q : V → K) (hp : ∀ z, bit (P z)) (hq : ∀ z, bit (Q z))
    (cp : ∀ u v z, secondDifference P u v z=secondDifference P u v 0)
    (cq : ∀ u v z, secondDifference Q u v z=secondDifference Q u v 0)
    (he : ∀ u v, S u v → secondDifference P u v 0=secondDifference Q u v 0) :
    ∀ u v, T u v → secondDifference P u v 0=secondDifference Q u v 0 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hz := quadratic_vanish_span S T hspan (fun z => P z+Q z)
    (fun z => bit_add _ _ (hp z) (hq z))
    (by
      intro u v z
      rw [secondDifference_add,secondDifference_add,cp u v z,cq u v z])
    (by
      intro u v h
      rw [secondDifference_add,he u v h]
      linear_combination secondDifference Q u v 0*h2)
  intro u v h
  have hh := hz u v h
  rw [secondDifference_add] at hh
  linear_combination hh-secondDifference Q u v 0*h2

theorem secondDifference_distinguishes_independent {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (P Q : V → K) (u v : V)
    (h : secondDifference P u v 0≠secondDifference Q u v 0) : independentProbe u v := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  refine ⟨?_,?_,?_⟩
  · intro hu
    apply h
    simp only [secondDifference,hu,zero_add]
    linear_combination (P v+P 0-Q v-Q 0)*h2
  · intro hv
    apply h
    simp only [secondDifference,hv,zero_add,add_zero]
    linear_combination (P u+P 0-Q u-Q 0)*h2
  · intro he
    apply h
    have hd : v+v=0 := by
      simpa only [two_smul] using ZModModule.char_nsmul_eq_zero 2 v
    simp only [secondDifference,he,zero_add,hd]
    linear_combination (P v+P 0-Q v-Q 0)*h2

theorem common_separating_probe {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (S T : V → V → Prop) (hspan : wedgeSpan T ≤ wedgeSpan S) (R : V → K)
    (hbad : ∀ Q : V → K, (∀ z, bit (Q z)) →
      (∀ u v z, secondDifference Q u v z=secondDifference Q u v 0) →
      ∃ u v, T u v ∧ secondDifference Q u v 0≠secondDifference R u v 0) :
    ∃ a b, independentProbe a b ∧ T a b ∧
      ∀ Q : V → K, (∀ z, bit (Q z)) →
        (∀ u v z, secondDifference Q u v z=secondDifference Q u v 0) →
        (∀ u v, S u v → secondDifference Q u v 0=secondDifference R u v 0) →
        secondDifference Q a b 0≠secondDifference R a b 0 := by
  classical
  by_cases hex : ∃ P : V → K, (∀ z, bit (P z)) ∧
      (∀ u v z, secondDifference P u v z=secondDifference P u v 0) ∧
      (∀ u v, S u v → secondDifference P u v 0=secondDifference R u v 0)
  · obtain ⟨P,hp,cp,ep⟩ := hex
    obtain ⟨a,b,ht,hd⟩ := hbad P hp cp
    refine ⟨a,b,secondDifference_distinguishes_independent P R a b hd,ht,?_⟩
    intro Q hq cq eq he
    have hab := quadratic_agreement_span S T hspan P Q hp hq cp cq
      (fun u v h => (ep u v h).trans (eq u v h).symm) a b ht
    exact hd (hab.trans he)
  · obtain ⟨a,b,ht,hd⟩ := hbad (fun _ => 0) (fun _ => Or.inl rfl) (fun _ _ _ => rfl)
    refine ⟨a,b,secondDifference_distinguishes_independent _ R a b hd,ht,?_⟩
    intro Q hq cq eq
    exact (hex ⟨Q,hq,cq,eq⟩).elim

-- This existence argument uses the audited general rank. It does not
-- assert that a particular archived list of R basis probes is independent.
set_option maxHeartbeats 2400000 in
theorem saturatedCertificate_of_obstruction_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k))
    (hbad : ∀ Q : (K × traceDual n k) → K, (∀ z, bit (Q z)) →
      (∀ u v z, secondDifference Q u v z=secondDifference Q u v 0) →
      ∃ u v, saturatedPair n k u v ∧
        secondDifference Q u v 0≠secondDifference (referenceLift n k) u v 0) :
    saturatedCertificate n k (2*n^2-5*n+2) := by
  classical
  letI := observationModule n k
  let r := Nat.choose (2*n-1) 2 - 2*n
  obtain ⟨q,hs,hi,hspan⟩ := wedge_basis_probes (saturatedPair n k) r
    (saturatedWedge_rank_fromPolars n hn hcard k hk hpol)
  let S (u v : K × traceDual n k) := ∃ i, q i=(u,v)
  obtain ⟨a,b,hab,ht,hex⟩ := common_separating_probe S (saturatedPair n k) hspan
    (referenceLift n k) hbad
  let p (i : Option (Fin r)) := Option.elim i (a,b) q
  have hp : probeCertifies n k p := by
    intro P hb he
    have hs' : ∀ u v, S u v → saturatedPair n k u v := by
      rintro u v ⟨i,h⟩
      simpa only [h] using hs i
    have he' : ∀ u v, S u v →
        signedCorrelation P u v=signedCorrelation (referenceLift n k) u v := by
      rintro u v ⟨i,h⟩
      have hi' : signedCorrelation P (q i).1 (q i).2=
          signedCorrelation (referenceLift n k) (q i).1 (q i).2 := he (some i)
      simpa only [h] using hi'
    have hc : ∀ t u v z, secondDifference (firstDifference P t) u v z=
        secondDifference (firstDifference P t) u v 0 := by
      apply spanning_degree_bound_fromPolars n hn hcard k hk hpol S hspan P hb
      intro u v h z
      rcases hs' u v h with hpos | hneg
      · have hh := (signedCorrelation_pos_iff P u v).mp ((he' u v h).trans hpos)
        exact (hh z).trans (hh 0).symm
      · have hh := (signedCorrelation_neg_iff P hb u v).mp ((he' u v h).trans hneg)
        exact (hh z).trans (hh 0).symm
    rcases thirdAtZero_of_spanning_fromPolars n hn hcard k hk hpol S hs' hspan P hb he' hc with h|h
    · have hq := (thirdAtZero_eq_zero_iff P).mp h
      have hh := hex P hb hq (fun u v huv =>
        (saturated_agreement_iff n hcard k P hb u v (hs' u v huv)).mp (he' u v huv) 0)
      exact (hh ((saturated_agreement_iff n hcard k P hb a b ht).mp (he none) 0)).elim
    · exact (signature_of_matching_third n hn hcard k hk S hs' hspan P hb he' h).2
  have hsize : Fintype.card (Option (Fin r))=2*n^2-5*n+2 := by
    rw [Fintype.card_option,Fintype.card_fin]
    exact aggregate_probe_count n hn
  let e := Fintype.equivFinOfCardEq hsize
  have hv (i) : independentProbe (p i).1 (p i).2 ∧ saturatedPair n k (p i).1 (p i).2 := by
    cases i with
    | none => exact ⟨hab,ht⟩
    | some j => exact ⟨hi j,hs j⟩
  refine ⟨fun i => p (e.symm i),fun i => (hv (e.symm i)).1,fun i => (hv (e.symm i)).2,?_⟩
  intro P hb he
  apply hp P hb
  intro i
  simpa only [Equiv.symm_apply_apply] using he (e i)

theorem saturatedCertificate_of_obstruction [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hbad : ∀ Q : (K × traceDual n k) → K, (∀ z, bit (Q z)) →
      (∀ u v z, secondDifference Q u v z=secondDifference Q u v 0) →
      ∃ u v, saturatedPair n k u v ∧
        secondDifference Q u v 0≠secondDifference (referenceLift n k) u v 0) :
    saturatedCertificate n k (2*n^2-5*n+2) := by
  exact saturatedCertificate_of_obstruction_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) hbad

-- The remaining input for a release relation is a coordinate assignment
-- realizing its constant parities on the actual reference lift.
def realizesPackedRows (n : ℕ) (k : K) (rows : List (ℕ × ℕ × ℕ)) : Prop :=
  ∃ b : ℕ → K × traceDual n k, ∀ r ∈ rows, ∀ z,
    secondDifference (referenceLift n k) (unpackDirection b r.1 (2*n-1))
      (unpackDirection b r.2.1 (2*n-1)) z=packedParity K r.2.2

set_option maxHeartbeats 1200000 in
theorem saturatedCertificate_of_packed_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) (rows : List (ℕ × ℕ × ℕ))
    (hcheck : packedRelationCheck (2*n-1) rows=true)
    (hreal : realizesPackedRows n k rows) :
    saturatedCertificate n k (2*n^2-5*n+2) := by
  letI := observationModule n k
  obtain ⟨b,hb⟩ := hreal
  apply saturatedCertificate_of_obstruction_fromPolars n hn hcard k hk hpol
  intro Q hQ hq
  by_contra h
  apply packedRelationCheck_obstruction b (2*n-1) rows hcheck Q hQ hq
  intro r hr
  let u := unpackDirection b r.1 (2*n-1)
  let v := unpackDirection b r.2.1 (2*n-1)
  have hd (z) : secondDifference (referenceLift n k) u v z=packedParity K r.2.2 :=
    hb r hr z
  have hs : saturatedPair n k u v := by
    by_cases hbit : r.2.2.testBit 0=true
    · apply Or.inr
      apply (signedCorrelation_neg_iff _ (referenceLift_bit n hcard k) u v).mpr
      intro z
      rw [hd]
      simp [packedParity,hbit]
    · apply Or.inl
      apply (signedCorrelation_pos_iff _ u v).mpr
      intro z
      rw [hd]
      simp [packedParity,hbit]
  have he : secondDifference Q u v 0=secondDifference (referenceLift n k) u v 0 := by
    by_contra hn'
    exact h ⟨u,v,hs,hn'⟩
  exact he.trans (hd 0)

theorem saturatedCertificate_of_packed [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) (rows : List (ℕ × ℕ × ℕ))
    (hcheck : packedRelationCheck (2*n-1) rows=true)
    (hreal : realizesPackedRows n k rows) :
    saturatedCertificate n k (2*n^2-5*n+2) := by
  exact saturatedCertificate_of_packed_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) rows hcheck hreal

theorem reference_third_add_left (n : ℕ) (k : K) (u v a b : K × traceDual n k) :
    thirdAtZero (referenceLift n k) (a+b) u v=
      thirdAtZero (referenceLift n k) a u v+thirdAtZero (referenceLift n k) b u v := by
  rcases a with ⟨a,c⟩
  rcases b with ⟨b,d⟩
  rcases u with ⟨x,y⟩
  rcases v with ⟨w,t⟩
  change thirdAtZero (referenceLift n k) (a+b,c+d) (x,y) (w,t)=_
  rw [reference_third,reference_third,reference_third]
  change traceF n ((t:K)*cubeB x (a+b))+traceF n ((y:K)*cubeB w (a+b))+
    traceF n (((c:K)+(d:K))*cubeB w x)=_
  simp only [cubeB_add_right,mul_add,add_mul,traceF_add (CharP.cast_eq_zero K 2)]
  ring

-- The reference has affine second differences. One value at zero and
-- one per spanning direction determine each entire signed observation.
theorem reference_affine_samples (n : ℕ) (k : K) (b : ℕ → K × traceDual n k)
    (m : ℕ) (hcover : ∀ z, ∃ w, unpackDirection b w m=z)
    (u v : K × traceDual n k) (c : K)
    (hz : secondDifference (referenceLift n k) u v 0=c)
    (hs : ∀ i < m, secondDifference (referenceLift n k) u v (b i)=c) :
    ∀ z, secondDifference (referenceLift n k) u v z=c := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have he (z) : thirdAtZero (referenceLift n k) z u v=0 ↔
      secondDifference (referenceLift n k) u v z=c := by
    unfold thirdAtZero
    rw [second_first_commute,zero_add,hz]
    constructor
    · intro h
      linear_combination h-c*h2
    · intro h
      rw [h]
      linear_combination c*h2
  have h0 := (he 0).mpr hz
  intro z
  obtain ⟨w,rfl⟩ := hcover z
  apply (he _).mp
  suffices aux : ∀ j ≤ m, thirdAtZero (referenceLift n k) (unpackDirection b w j) u v=0 by
    exact aux m le_rfl
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    rw [unpackDirection,reference_third_add_left,ih (by omega),zero_add]
    split
    · exact (he _).mpr (hs j (by omega))
    · exact h0

def releaseSamples (n : ℕ) (k : K) (rows : List (ℕ × ℕ × ℕ)) : Prop :=
  ∃ b : ℕ → K × traceDual n k,
    (∀ z, ∃ w, unpackDirection b w (2*n-1)=z) ∧
    ∀ r ∈ rows, ∀ z, (z=0 ∨ ∃ i < 2*n-1, z=b i) →
      secondDifference (referenceLift n k) (unpackDirection b r.1 (2*n-1))
        (unpackDirection b r.2.1 (2*n-1)) z=packedParity K r.2.2

theorem releaseSamples_realize (n : ℕ) (k : K) (rows : List (ℕ × ℕ × ℕ))
    (hs : releaseSamples n k rows) : realizesPackedRows n k rows := by
  obtain ⟨b,hc,he⟩ := hs
  refine ⟨b,?_⟩
  intro r hr
  exact reference_affine_samples n k b (2*n-1) hc _ _ _
    (he r hr 0 (Or.inl rfl)) (fun i hi => he r hr (b i) (Or.inr ⟨i,hi,rfl⟩))

theorem saturatedCertificate_of_samples_fromPolars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hpol : saturatedPolars n k=Set.range (explicitPolar n k)) (rows : List (ℕ × ℕ × ℕ))
    (hcheck : packedRelationCheck (2*n-1) rows=true)
    (hs : releaseSamples n k rows) :
    saturatedCertificate n k (2*n^2-5*n+2) :=
  saturatedCertificate_of_packed_fromPolars n hn hcard k hk hpol rows hcheck
    (releaseSamples_realize n k rows hs)

theorem saturatedCertificate_of_samples [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) (rows : List (ℕ × ℕ × ℕ))
    (hcheck : packedRelationCheck (2*n-1) rows=true)
    (hs : releaseSamples n k rows) :
    saturatedCertificate n k (2*n^2-5*n+2) := by
  exact saturatedCertificate_of_samples_fromPolars n hn hcard k hk
    (saturatedPolars_eq_range n hn hcard k hk) rows hcheck hs

-- Section 6 numerical replay. A word stores x in the low n bits and the
-- quotient dual index in the next n-1 bits. p includes its monic term.
def packedMulLoop (n p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | steps+1, a, b =>
    let shifted := a <<< 1
    let reduced := if shifted.testBit n then shifted ^^^ p else shifted
    (if b.testBit 0 then a else 0) ^^^ packedMulLoop n p steps reduced (b >>> 1)

def packedCube (n p x : ℕ) : ℕ :=
  packedMulLoop n p n (packedMulLoop n p n x x) x

-- Remove the pivot coordinate after clearing it with the output line.
def packedProjection (k pivot x : ℕ) : ℕ :=
  let u := if x.testBit pivot then x ^^^ k else x
  (u &&& (2^pivot-1)) ^^^ ((u >>> (pivot+1)) <<< pivot)

-- XOR folding gives the parity of the low 16 bits. The release uses
-- at most 11 bits after projection.
def packedParity16 (u : ℕ) : ℕ :=
  let a := u ^^^ (u >>> 8)
  let b := a ^^^ (a >>> 4)
  let c := b ^^^ (b >>> 2)
  (c ^^^ (c >>> 1)) &&& 1

def packedLow (n z : ℕ) : ℕ := z &&& (2^n-1)

def packedDot (n k pivot w a : ℕ) : ℕ :=
  packedParity16 ((w >>> n) &&& packedProjection k pivot a)

def packedReference (n p k pivot z : ℕ) : ℕ :=
  packedDot n k pivot (packedLow (2*n-1) z) (packedLow n (packedCube n p (packedLow n z)))

def packedFourPoint (f : ℕ → ℕ) (u v z : ℕ) : ℕ :=
  ((f ((z ^^^ u) ^^^ v) ^^^ f (z ^^^ u)) ^^^ f (z ^^^ v)) ^^^ f z

def packedSampleCheck (m : ℕ) (f : ℕ → ℕ) (rows : List (ℕ × ℕ × ℕ)) : Bool :=
  rows.all fun r =>
    (0 :: (List.range m).map (fun i => 2^i)).all fun z =>
      packedFourPoint f r.1 r.2.1 z == r.2.2

theorem unpackDirection_single {V : Type*} [AddCommGroup V]
    (b : ℕ → V) (i m : ℕ) :
    unpackDirection b (2^i) m= if i < m then b i else 0 := by
  induction m with
  | zero => simp [unpackDirection]
  | succ m ih =>
    rw [unpackDirection,ih,Nat.testBit_two_pow]
    by_cases hi : i=m
    · subst i
      simp
    · have ht : i < m+1 ↔ i < m := by omega
      simp [hi,ht]

-- A coordinate chart identifies the truth function once for the whole
-- field. Its statement mentions neither a probe list nor its signs.
def packedChart (n : ℕ) (k : K) (f : ℕ → ℕ) : Prop :=
  ∃ b : ℕ → K × traceDual n k,
    (∀ z, ∃ w, unpackDirection b w (2*n-1)=z) ∧
    ∀ w, referenceLift n k (unpackDirection b w (2*n-1))=packedParity K (f w)

theorem packedFourPoint_correct {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (b : ℕ → V) (m : ℕ) (P : V → K) (f : ℕ → ℕ)
    (he : ∀ w, P (unpackDirection b w m)=packedParity K (f w))
    (u v z : ℕ) :
    secondDifference P (unpackDirection b u m) (unpackDirection b v m)
      (unpackDirection b z m)=packedParity K (packedFourPoint f u v z) := by
  unfold packedFourPoint
  simp only [packedParity_xor,← he,unpackDirection_xor,secondDifference]

theorem packedSampleCheck_realize (n : ℕ) (k : K) (f : ℕ → ℕ)
    (rows : List (ℕ × ℕ × ℕ)) (hc : packedChart n k f)
    (hs : packedSampleCheck (2*n-1) f rows=true) :
    releaseSamples n k rows := by
  letI := observationModule n k
  obtain ⟨b,hcover,he⟩ := hc
  refine ⟨b,hcover,?_⟩
  intro r hr z hz
  unfold packedSampleCheck at hs
  have ha := List.all_eq_true.mp hs r hr
  obtain ⟨w,hw,hz'⟩ : ∃ w ∈ (0 :: (List.range (2*n-1)).map (fun i => 2^i)),
      unpackDirection b w (2*n-1)=z := by
    rcases hz with rfl | ⟨i,hi,rfl⟩
    · exact ⟨0,List.mem_cons_self,unpackDirection_zero b _⟩
    · refine ⟨2^i,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩),?_⟩
      rw [unpackDirection_single,if_pos hi]
  have ht : packedFourPoint f r.1 r.2.1 w=r.2.2 :=
    beq_iff_eq.mp (List.all_eq_true.mp ha w hw)
  rw [← hz',packedFourPoint_correct b _ _ f he,ht]

set_option maxHeartbeats 10000000 in
theorem releaseSampleCheck_7_1 :
    packedSampleCheck 13 (packedReference 7 131 1 0) releaseRows_7_1=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseSampleCheck_8_1 :
    packedSampleCheck 15 (packedReference 8 283 1 0) releaseRows_8_1=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseSampleCheck_8_2 :
    packedSampleCheck 15 (packedReference 8 283 2 1) releaseRows_8_2=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseSampleCheck_8_4 :
    packedSampleCheck 15 (packedReference 8 283 4 2) releaseRows_8_4=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseSampleCheck_9_1 :
    packedSampleCheck 17 (packedReference 9 529 1 0) releaseRows_9_1=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseSampleCheck_10_1 :
    packedSampleCheck 19 (packedReference 10 1033 1 0) releaseRows_10_1=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseSampleCheck_10_2 :
    packedSampleCheck 19 (packedReference 10 1033 2 1) releaseRows_10_2=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseSampleCheck_10_3 :
    packedSampleCheck 19 (packedReference 10 1033 3 0) releaseRows_10_3=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseSampleCheck_11_1 :
    packedSampleCheck 21 (packedReference 11 2053 1 0) releaseRows_11_1=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseSampleCheck_12_1 :
    packedSampleCheck 23 (packedReference 12 4179 1 0) releaseRows_12_1=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseSampleCheck_12_2 :
    packedSampleCheck 23 (packedReference 12 4179 2 1) releaseRows_12_2=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseSampleCheck_12_3 :
    packedSampleCheck 23 (packedReference 12 4179 3 0) releaseRows_12_3=true := by
  decide +kernel

-- Binary polynomial evaluation, truncated at a specified width.
def packedScalar (x : K) (n a : ℕ) : K :=
  unpackDirection (fun i => x^i) a n

theorem packedScalar_succ (x : K) (n a : ℕ) :
    packedScalar x (n+1) a=packedScalar x n a+(if a.testBit n then x^n else 0) := rfl

theorem packedScalar_zero (x : K) (n : ℕ) : packedScalar x n 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [packedScalar_succ,ih]

theorem packedScalar_xor (x : K) (n a b : ℕ) :
    packedScalar x n (a ^^^ b)=packedScalar x n a+packedScalar x n b := by
  letI : Module (ZMod 2) K := AddCommGroup.zmodModule (by
    intro z
    rw [two_smul]
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    linear_combination z*h2)
  exact unpackDirection_xor (fun i => x^i) a b n

theorem packedScalar_shift (x : K) (n a : ℕ) :
    packedScalar x (n+1) (a <<< 1)=x*packedScalar x n a := by
  induction n with
  | zero => simp [packedScalar,unpackDirection,Nat.testBit_shiftLeft]
  | succ n ih =>
    rw [packedScalar_succ,ih,packedScalar_succ x n a]
    simp only [Nat.testBit_shiftLeft,show decide (n+1 ≥ 1)=true by simp,
      Bool.true_and,Nat.add_sub_cancel,pow_succ]
    split <;> ring

theorem packedScalar_tail (x : K) (n b : ℕ) :
    packedScalar x (n+1) b=packedParity K b+x*packedScalar x n (b >>> 1) := by
  induction n with
  | zero => simp [packedScalar,unpackDirection,packedParity]
  | succ n ih =>
    rw [packedScalar_succ,ih,packedScalar_succ x n (b >>> 1),Nat.testBit_shiftRight,
      Nat.add_comm 1 n,pow_succ]
    split <;> ring

theorem packedScalar_reduce (x : K) (n p : ℕ) (ht : p.testBit n=true)
    (hp : packedScalar x (n+1) p=0) (a : ℕ) :
    packedScalar x n (if (a <<< 1).testBit n then (a <<< 1) ^^^ p else (a <<< 1)) =
      x*packedScalar x n a := by
  rw [← packedScalar_shift x n a]
  split
  next h =>
    have hz : ((a <<< 1) ^^^ p).testBit n=false := by simp [Nat.testBit_xor,h,ht]
    have he := packedScalar_xor x (n+1) (a <<< 1) p
    rw [hp,add_zero,packedScalar_succ x n ((a <<< 1) ^^^ p),hz] at he
    simpa using he
  next h =>
    rw [packedScalar_succ,if_neg h,add_zero]

theorem packedMulLoop_correct (x : K) (n p : ℕ) (ht : p.testBit n=true)
    (hp : packedScalar x (n+1) p=0) (steps a b : ℕ) :
    packedScalar x n (packedMulLoop n p steps a b)=
      packedScalar x n a*packedScalar x steps b := by
  induction steps generalizing a b with
  | zero =>
    have hz : packedScalar x n 0=0 := packedScalar_zero x n
    rw [packedMulLoop,hz]
    change 0=packedScalar x n a*0
    rw [mul_zero]
  | succ steps ih =>
    have hbit : packedScalar x n (if b.testBit 0 then a else 0)=
        packedScalar x n a*packedParity K b := by
      have hz : packedScalar x n 0=0 := packedScalar_zero x n
      unfold packedParity
      split <;> simp [hz]
    simp only [packedMulLoop]
    rw [packedScalar_xor,hbit,ih,packedScalar_reduce x n p ht hp,packedScalar_tail x steps b]
    ring

theorem packedCube_correct (x : K) (n p : ℕ) (ht : p.testBit n=true)
    (hp : packedScalar x (n+1) p=0) (a : ℕ) :
    packedScalar x n (packedCube n p a)=(packedScalar x n a)^3 := by
  unfold packedCube
  rw [packedMulLoop_correct x n p ht hp,packedMulLoop_correct x n p ht hp]
  ring

-- Binary-linear coordinate identities.
theorem packedLow_succ (m z : ℕ) : packedLow (m+1) z =
    packedLow m z ^^^ (if z.testBit m then 2^m else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold packedLow
  by_cases hi : i=m
  · subst i
    cases hz : z.testBit m <;> simp [hz,Nat.testBit_two_pow,Nat.testBit_and]
  · have ht : i < m+1 ↔ i < m := by omega
    cases hz : z.testBit m <;> simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,
      Nat.testBit_xor,ht,hz] <;> simp [Nat.testBit_two_pow,Ne.symm hi]

theorem packedLow_apply {W : Type*} [AddCommGroup W] (f : ℕ → W)
    (hf : ∀ a b, f (a ^^^ b)=f a+f b) (m z : ℕ) :
    f (packedLow m z)=unpackDirection (fun i => f (2^i)) z m := by
  have h0 : f 0=0 := by
    have hh := hf 0 0
    rw [Nat.xor_zero] at hh
    exact add_left_cancel (hh.symm.trans (add_zero _).symm)
  induction m with
  | zero => simp [packedLow,unpackDirection,h0]
  | succ m ih =>
    rw [packedLow_succ,hf,ih,unpackDirection]
    split <;> simp [h0]

theorem unpackDirection_apply {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (f : V → W) (hf : ∀ a b, f (a+b)=f a+f b)
    (b : ℕ → V) (c : ℕ → W) (z m : ℕ) (hc : ∀ i < m, f (b i)=c i) :
    f (unpackDirection b z m)=unpackDirection c z m := by
  have h0 : f 0=0 := by
    have hh := hf 0 0
    rw [add_zero] at hh
    exact add_left_cancel (hh.symm.trans (add_zero _).symm)
  induction m with
  | zero => exact h0
  | succ m ih =>
    change f (unpackDirection b z m + if z.testBit m then b m else 0) =
      unpackDirection c z m + if z.testBit m then c m else 0
    rw [hf,ih (fun i hi => hc i (by omega))]
    split
    · rw [hc m (by omega)]
    · rw [h0]

theorem packedScalar_low (x : K) (n z : ℕ) :
    packedScalar x n (packedLow n z)=packedScalar x n z := by
  rw [packedLow_apply _ (packedScalar_xor x n)]
  unfold packedScalar
  refine unpackDirection_apply (fun a : K => a) (fun _ _ => rfl)
    (fun i => unpackDirection (fun j => x^j) (2^i) n) (fun i => x^i) z n ?_
  intro i hi
  simp [unpackDirection_single,hi]

theorem packedProjection_xor (k pivot u v : ℕ) :
    packedProjection k pivot (u ^^^ v)=packedProjection k pivot u ^^^ packedProjection k pivot v := by
  let clearBit := fun a : ℕ => if a.testBit pivot then a ^^^ k else a
  have he : clearBit (u ^^^ v)=clearBit u ^^^ clearBit v := by
    unfold clearBit
    rw [Nat.testBit_xor]
    cases u.testBit pivot <;> cases v.testBit pivot <;> simp
    all_goals try ac_rfl
    all_goals
      rw [show u ^^^ k ^^^ (v ^^^ k) = u ^^^ v ^^^ (k ^^^ k) by ac_rfl]
      simp
  simp only [packedProjection]
  unfold clearBit at he
  rw [he,Nat.and_xor_distrib_right,Nat.shiftRight_xor_distrib,Nat.shiftLeft_xor_distrib]
  ac_rfl

theorem packedParity16_xor (u v : ℕ) :
    packedParity16 (u ^^^ v)=packedParity16 u ^^^ packedParity16 v := by
  have step (a b i : ℕ) : (a ^^^ b) ^^^ ((a ^^^ b) >>> i) =
      (a ^^^ (a >>> i)) ^^^ (b ^^^ (b >>> i)) := by
    rw [Nat.shiftRight_xor_distrib]
    ac_rfl
  unfold packedParity16
  simp only [step,Nat.and_xor_distrib_right]

theorem packedDot_left (n k pivot u v a : ℕ) :
    packedDot n k pivot (u ^^^ v) a=packedDot n k pivot u a ^^^ packedDot n k pivot v a := by
  unfold packedDot
  rw [Nat.shiftRight_xor_distrib,Nat.and_xor_distrib_right,packedParity16_xor]

theorem packedDot_right (n k pivot w a b : ℕ) :
    packedDot n k pivot w (a ^^^ b)=packedDot n k pivot w a ^^^ packedDot n k pivot w b := by
  unfold packedDot
  rw [packedProjection_xor,Nat.and_xor_distrib_left,packedParity16_xor]

-- It suffices to identify the coordinates on the basis and the trace
-- pairing matrix. These conditions do not involve a cube or any probes.
def releaseFrame (n : ℕ) (k x : K) (line pivot : ℕ) : Prop :=
  ∃ b : ℕ → K × traceDual n k,
    (∀ z, ∃ w, unpackDirection b w (2*n-1)=z) ∧
    (∀ i < 2*n-1, (b i).1= if i < n then x^i else 0) ∧
    (∀ i < 2*n-1, ∀ j < n, traceF n (((b i).2:K)*x^j)=
      packedParity K (packedDot n line pivot (2^i) (2^j)))

theorem packedScalar_extend (x : K) (n z m : ℕ) (hn : n ≤ m) :
    unpackDirection (fun i => if i < n then x^i else 0) z m=packedScalar x n z := by
  induction m, hn using Nat.le_induction with
  | base =>
    unfold packedScalar
    exact unpackDirection_apply (fun a : K => a) (fun _ _ => rfl)
      (fun i => if i < n then x^i else 0) (fun i => x^i) z n (by intro i hi; simp [hi])
  | succ m hm ih =>
    rw [unpackDirection,ih]
    simp [Nat.not_lt.mpr hm]

set_option maxHeartbeats 1500000 in
theorem releaseFrame_chart (n : ℕ) (k x : K) (p line pivot : ℕ)
    (ht : p.testBit n=true) (hp : packedScalar x (n+1) p=0)
    (hf : releaseFrame n k x line pivot) :
    packedChart n k (packedReference n p line pivot) := by
  obtain ⟨b,hc,hx,hy⟩ := hf
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have he (i) (hi : i < 2*n-1) (a : ℕ) :
      traceF n (((b i).2:K)*packedScalar x n a)=
      packedParity K (packedDot n line pivot (2^i) (packedLow n a)) := by
    let f := fun v : ℕ => packedParity K (packedDot n line pivot (2^i) v)
    have hadd (u v : ℕ) : f (u ^^^ v)=f u+f v := by
      unfold f
      rw [packedDot_right,packedParity_xor]
    change _=f (packedLow n a)
    rw [packedLow_apply f hadd]
    exact unpackDirection_apply (fun t : K => traceF n (((b i).2:K)*t))
      (by intro u v; rw [mul_add,traceF_add h2]) (fun j => x^j) _ a n (hy i hi)
  have hy' (w a : ℕ) :
      traceF n (((unpackDirection b w (2*n-1)).2:K)*packedScalar x n a)=
      packedParity K (packedDot n line pivot (packedLow (2*n-1) w) (packedLow n a)) := by
    let f := fun u : ℕ => packedParity K (packedDot n line pivot u (packedLow n a))
    have hadd (u v : ℕ) : f (u ^^^ v)=f u+f v := by
      unfold f
      rw [packedDot_left,packedParity_xor]
    change _=f (packedLow (2*n-1) w)
    rw [packedLow_apply f hadd]
    refine unpackDirection_apply
      (fun t : K × traceDual n k => traceF n ((t.2:K)*packedScalar x n a))
      ?_ b _ w (2*n-1) (fun i hi => he i hi a)
    intro u v
    change traceF n (((u.2:K)+(v.2:K))*packedScalar x n a)=_
    rw [add_mul,traceF_add h2]
  refine ⟨b,hc,?_⟩
  intro w
  have hx' : (unpackDirection b w (2*n-1)).1=packedScalar x n w := by
    rw [← packedScalar_extend x n w (2*n-1) (by omega)]
    exact unpackDirection_apply (fun t : K × traceDual n k => t.1)
      (fun _ _ => rfl) b _ w _ hx
  simp only [referenceLift,packedReference]
  rw [hx',← hy',packedCube_correct x n p ht hp,packedScalar_low]

theorem releaseFrame_samples (n : ℕ) (k x : K) (p line pivot : ℕ)
    (ht : p.testBit n=true) (hp : packedScalar x (n+1) p=0)
    (hf : releaseFrame n k x line pivot) (rows : List (ℕ × ℕ × ℕ))
    (hs : packedSampleCheck (2*n-1) (packedReference n p line pivot) rows=true) :
    releaseSamples n k rows :=
  packedSampleCheck_realize n k _ rows (releaseFrame_chart n k x p line pivot ht hp hf) hs

-- Trace tests and a left inverse for the release coordinates.
def packedTraceLoop (n p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, a => a ^^^ packedTraceLoop n p j (packedMulLoop n p n a a)

theorem packedTraceLoop_correct (x : K) (n p : ℕ) (ht : p.testBit n=true)
    (hp : packedScalar x (n+1) p=0) (j a : ℕ) :
    packedScalar x n (packedTraceLoop n p j a)=traceF j (packedScalar x n a) := by
  induction j generalizing a with
  | zero => simp [packedTraceLoop,packedScalar_zero,traceF]
  | succ j ih =>
    rw [packedTraceLoop,packedScalar_xor,ih,packedMulLoop_correct x n p ht hp,
      ← pow_two,add_comm,traceF_shift]
    simp only [traceF,Finset.sum_range_succ]

def packedTraceProduct (n p a b : ℕ) : ℕ :=
  packedTraceLoop n p n (packedMulLoop n p n a b)

theorem packedTraceProduct_correct (x : K) (n p : ℕ) (ht : p.testBit n=true)
    (hp : packedScalar x (n+1) p=0) (a b : ℕ) :
    traceF n (packedScalar x n a*packedScalar x n b)=
      packedScalar x n (packedTraceProduct n p a b) := by
  rw [packedTraceProduct,packedTraceLoop_correct x n p ht hp,packedMulLoop_correct x n p ht hp]

theorem packedScalar_one (x : K) (n : ℕ) (hn : 0 < n) :
    packedScalar x n 1=1 := by
  have h := unpackDirection_single (fun i => x^i) 0 n
  simpa [packedScalar,hn] using h

theorem unpackDirection_coordinate (i w m : ℕ) :
    unpackDirection (fun j => if i=j then (1:K) else 0) w m=
      if i < m then (if w.testBit i then 1 else 0) else 0 := by
  induction m with
  | zero => simp [unpackDirection]
  | succ m ih =>
    rw [unpackDirection,ih]
    by_cases hi : i=m
    · subst i
      simp
    · have hl : i < m+1 ↔ i < m := by omega
      simp [hi,hl]

theorem unpackDirection_cover {V : Type*} [AddCommGroup V] [Fintype V]
    (b : ℕ → V) (m : ℕ) (hc : Fintype.card V=2^m)
    (f : ℕ → V → K) (hf : ∀ i u v, f i (u+v)=f i u+f i v)
    (hb : ∀ i < m, ∀ j < m, f i (b j)=if i=j then 1 else 0) :
    ∀ z, ∃ w, unpackDirection b w m=z := by
  let g : Fin (2^m) → V := fun w => unpackDirection b w.val m
  have he (w : Fin (2^m)) (i : ℕ) (hi : i < m) :
      f i (g w)=if w.val.testBit i then 1 else 0 := by
    unfold g
    rw [unpackDirection_apply (f i) (hf i) b (fun j => if i=j then 1 else 0)
      w.val m (hb i hi),unpackDirection_coordinate,if_pos hi]
  have hinj : Function.Injective g := by
    intro u v huv
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < m
    · have h := congrArg (f i) huv
      rw [he u i hi,he v i hi] at h
      cases hu : u.val.testBit i <;> cases hv : v.val.testBit i <;> simp [hu,hv] at h ⊢
    · have hl : (2:ℕ)^m ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le u.isLt hl),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le v.isLt hl)]
  have hbij := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hinj,by rw [Fintype.card_fin,hc]⟩
  intro z
  obtain ⟨w,hw⟩ := hbij.2 z
  exact ⟨w.val,hw⟩

def packedFrameX (n i : ℕ) : ℕ := if i < n then 2^i else 0

def packedFrameY (n : ℕ) (d : List ℕ) (i : ℕ) : ℕ := if i < n then 0 else (d[i]?.getD 0)

def packedFrameCheck (n p line pivot : ℕ) (d : List ℕ) : Bool :=
  (packedTraceProduct n p (d[pivot]?.getD 0) line == 1) &&
  (List.range (2*n-1)).all fun i =>
    (packedTraceProduct n p (packedFrameY n d i) line == 0) &&
    ((List.range n).all fun j =>
      packedTraceProduct n p (packedFrameY n d i) (2^j) ==
        (if (packedDot n line pivot (2^i) (2^j)).testBit 0 then 1 else 0)) &&
    ((List.range (2*n-1)).all fun j =>
      (if i < n then packedTraceProduct n p (d[i]?.getD 0) (packedFrameX n j) else
        packedTraceProduct n p (packedFrameY n d j) (2^(if i-n < pivot then i-n else i-n+1))) ==
        (if i=j then 1 else 0))

set_option maxHeartbeats 2000000 in
theorem packedFrameCheck_realize [Fintype K] (n : ℕ) (hn : 0 < n)
    (hcard : Fintype.card K=2^n) (k x : K) (p line pivot : ℕ)
    (ht : p.testBit n=true) (hp : packedScalar x (n+1) p=0)
    (hl : packedScalar x n line=k) (d : List ℕ)
    (hc : packedFrameCheck n p line pivot d=true) :
    releaseFrame n k x line pivot := by
  simp only [packedFrameCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at hc
  have hprod := packedTraceProduct_correct x n p ht hp
  have hline (a : ℕ) : traceF n (packedScalar x n a*k)=
      packedScalar x n (packedTraceProduct n p a line) := by rw [← hl,hprod]
  have hk : k≠0 := by
    have h := hline (d[pivot]?.getD 0)
    rw [hc.1,packedScalar_one x n hn] at h
    intro hz
    simp [hz,traceF] at h
  have hy (i : ℕ) (hi : i < 2*n-1) : packedScalar x n (packedFrameY n d i) ∈ traceDual n k := by
    change traceF n (packedScalar x n (packedFrameY n d i)*k)=0
    rw [hline,(hc.2 i hi).1.1,packedScalar_zero]
  let b : ℕ → K × traceDual n k := fun i =>
    (packedScalar x n (packedFrameX n i),
      if hi : i < 2*n-1 then ⟨packedScalar x n (packedFrameY n d i),hy i hi⟩ else 0)
  have hb (i : ℕ) (hi : i < 2*n-1) : ((b i).2:K)=packedScalar x n (packedFrameY n d i) := by
    simp [b,hi]
  let f : ℕ → K × traceDual n k → K := fun i v =>
    if i < n then traceF n (packedScalar x n (d[i]?.getD 0)*v.1)
    else traceF n ((v.2:K)*packedScalar x n (2^(if i-n < pivot then i-n else i-n+1)))
  have hf (i) (u v : K × traceDual n k) : f i (u+v)=f i u+f i v := by
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    have hsum : ((u+v).2:K)=(u.2:K)+(v.2:K) := rfl
    have hfst : (u+v).1=u.1+v.1 := rfl
    unfold f
    by_cases hi : i < n
    · simp only [if_pos hi,hfst,mul_add,traceF_add h2]
    · simp only [if_neg hi,hsum,add_mul,traceF_add h2]
  have hleft (i) (hi : i < 2*n-1) (j) (hj : j < 2*n-1) :
      f i (b j)=if i=j then 1 else 0 := by
    have h := (hc.2 i hi).2 j hj
    have he : (b j).1=packedScalar x n (packedFrameX n j) := rfl
    unfold f
    rw [he,hb j hj,hprod,hprod]
    by_cases hi' : i < n
    · rw [if_pos hi'] at h ⊢
      rw [h]
      split <;> simp [packedScalar_zero,packedScalar_one x n hn]
    · rw [if_neg hi'] at h ⊢
      rw [h]
      split <;> simp [packedScalar_zero,packedScalar_one x n hn]
  refine ⟨b,unpackDirection_cover b _ (observationDomain_card n hn hcard k hk) f hf hleft,?_,?_⟩
  · intro i _
    change packedScalar x n (packedFrameX n i)=_
    by_cases hi : i < n
    · simp [packedFrameX,hi,packedScalar,unpackDirection_single]
    · simp [packedFrameX,hi,packedScalar_zero]
  · intro i hi j hj
    have hx : packedScalar x n (2^j)=x^j := by simp [packedScalar,unpackDirection_single,hj]
    rw [hb i hi,← hx,hprod,(hc.2 i hi).1.2 j hj]
    unfold packedParity
    split <;> simp [packedScalar_zero,packedScalar_one x n hn]

set_option maxHeartbeats 10000000 in
theorem releaseFrameCheck_7_1 :
    packedFrameCheck 7 131 1 0
      [1,64,32,16,8,4,2,64,32,16,8,4,2]=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseFrameCheck_8_1 :
    packedFrameCheck 8 283 1 0
      [41,176,88,5,166,83,164,82,176,88,5,166,83,164,82]=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseFrameCheck_8_2 :
    packedFrameCheck 8 283 2 1
      [41,176,88,5,166,83,164,82,41,88,5,166,83,164,82]=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseFrameCheck_8_4 :
    packedFrameCheck 8 283 4 2
      [41,176,88,5,166,83,164,82,41,176,5,166,83,164,82]=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseFrameCheck_9_1 :
    packedFrameCheck 9 529 1 0
      [281,388,194,97,33,280,140,70,35,388,194,97,33,280,140,70,35]=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseFrameCheck_10_1 :
    packedFrameCheck 10 1033 1 0
      [129,580,290,16,8,4,2,1,516,258,580,290,16,8,4,2,1,516,258]=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseFrameCheck_10_2 :
    packedFrameCheck 10 1033 2 1
      [129,580,290,16,8,4,2,1,516,258,129,290,16,8,4,2,1,516,258]=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseFrameCheck_10_3 :
    packedFrameCheck 10 1033 3 0
      [129,580,290,16,8,4,2,1,516,258,709,290,16,8,4,2,1,516,258]=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseFrameCheck_11_1 :
    packedFrameCheck 11 2053 1 0
      [1367,1705,513,1282,641,1346,673,1362,681,1366,683,1705,513,1282,641,1346,673,1362,681,1366,683]=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseFrameCheck_12_1 :
    packedFrameCheck 12 4179 1 0
      [2089,1044,522,261,130,65,32,16,8,4,2,1,1044,522,261,130,65,32,16,8,4,2,1]=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseFrameCheck_12_2 :
    packedFrameCheck 12 4179 2 1
      [2089,1044,522,261,130,65,32,16,8,4,2,1,2089,522,261,130,65,32,16,8,4,2,1]=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem releaseFrameCheck_12_3 :
    packedFrameCheck 12 4179 3 0
      [2089,1044,522,261,130,65,32,16,8,4,2,1,3133,522,261,130,65,32,16,8,4,2,1]=true := by
  decide +kernel

-- A root in the algebraic closure is fixed by the size-q Frobenius.
def packedSquares (n p : ℕ) : ℕ → ℕ
  | 0 => 2
  | j+1 => packedMulLoop n p n (packedSquares n p j) (packedSquares n p j)

theorem packedSquares_correct (x : K) (n p : ℕ) (hn : 1 < n)
    (ht : p.testBit n=true) (hp : packedScalar x (n+1) p=0) (j : ℕ) :
    packedScalar x n (packedSquares n p j)=x^(2^j) := by
  induction j with
  | zero =>
    have h := unpackDirection_single (fun i => x^i) 1 n
    simpa [packedSquares,packedScalar,hn] using h
  | succ j ih =>
    rw [packedSquares,packedMulLoop_correct x n p ht hp,ih,← pow_two,← pow_mul,pow_succ]

open Polynomial in
theorem packedRoot_descend [Fintype K] (n p : ℕ) (hn : 1 < n)
    (hcard : Fintype.card K=2^n) (ht : p.testBit n=true)
    (hs : packedSquares n p n=2)
    (a : AlgebraicClosure K) (ha : packedScalar a (n+1) p=0) :
    ∃ x : K, algebraMap K (AlgebraicClosure K) x=a := by
  have hq : a^(Nat.card K)=a := by
    rw [Nat.card_eq_fintype_card,hcard,← packedSquares_correct a n p hn ht ha n,hs]
    have h := unpackDirection_single (fun i => a^i) 1 n
    simpa [packedScalar,hn] using h
  have hspl : Splits (X ^ Nat.card K - X : K[X]) := splits_X_pow_nat_card_sub_X
  have hne : (X ^ Nat.card K - X : K[X]) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact X_pow_sub_X_ne_zero Fintype.one_lt_card
  have hr : ((X ^ Nat.card K - X : K[X]).map (algebraMap K (AlgebraicClosure K))).IsRoot a := by
    rw [IsRoot.def,Polynomial.map_sub,Polynomial.map_pow,map_X,eval_sub,eval_pow,eval_X,hq,sub_self]
  exact hspl.mem_range_of_isRoot hne hr

-- Independent elimination. Label 2 marks an auxiliary coordinate, never an observed parity.


def rankWidth : ℕ → ℕ
  | 0 => 0
  | m+1 => m + rankWidth m

def rankWord (u v : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 2^m * rankWord u v m +
      (((if u.testBit m then v else 0) ^^^ (if v.testBit m then u else 0)) &&& (2^m-1))

def rankPivot : ℕ → List ℕ → Bool
  | 0, _ => true
  | _+1, [] => false
  | d+1, p::ps => (2^d ≤ p && p < 2^(d+1)) &&
      rankPivot d (ps.map (fun a => if a.testBit d then a ^^^ p else a))

def rankComplement (rs : List (ℕ × ℕ × ℕ)) := rs.filter (fun r => r.2.2 == 2)

def rankObserved (rs : List (ℕ × ℕ × ℕ)) := rs.filter (fun r => r.2.2 != 2)

def rankCheck (m c : ℕ) (rs : List (ℕ × ℕ × ℕ)) : Bool :=
  ((rankComplement rs).length == c) &&
    rankPivot (rankWidth m) (rs.map fun r => rankWord r.1 r.2.1 m)

theorem rankPivot_sound (P : ℕ → Prop) (hz : P 0)
    (hx : ∀ a b, P a → P b → P (a ^^^ b))
    (d : ℕ) (rs : List ℕ) (hc : rankPivot d rs=true) (hr : ∀ r ∈ rs, P r) :
    ∀ w < 2^d, P w := by
  induction d generalizing rs with
  | zero =>
    intro w hw
    rw [pow_zero] at hw
    rwa [show w=0 by omega]
  | succ d ih =>
    cases rs with
    | nil => simp [rankPivot] at hc
    | cons p ps =>
      simp only [rankPivot,Bool.and_eq_true,decide_eq_true_eq] at hc
      have hp := hr p List.mem_cons_self
      have hs := ih _ hc.2 (by
        intro x h
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
        have h' := hr a (List.mem_cons_of_mem p ha)
        split
        · exact hx a p h' hp
        · exact h')
      intro w hw
      by_cases h : w < 2^d
      · exact hs w h
      have hlow : w ^^^ p < 2^d := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        rcases eq_or_lt_of_le hi with hi | hi
        · subst i
          rw [Nat.testBit_xor,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
            (Nat.le_of_not_gt h) hw,
            Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hc.1.1 hc.1.2]
          rfl
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.xor_lt_two_pow hw hc.1.2)
            (Nat.pow_le_pow_right (by decide) hi))
      simpa [Nat.xor_assoc] using hx (w ^^^ p) p (hs _ hlow) hp

theorem rankWord_bound (u v m : ℕ) : rankWord u v m < 2^rankWidth m := by
  induction m with
  | zero => simp [rankWord,rankWidth]
  | succ m ih =>
    rw [rankWidth,rankWord,pow_add]
    have hb := Nat.mul_le_mul_left (2^m) (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hb
    rw [Nat.and_two_pow_sub_one_eq_mod]
    refine lt_of_lt_of_le ?_ hb
    gcongr
    exact Nat.mod_lt _ (by positivity)

def rankRows_7_1 : List (ℕ × ℕ × ℕ) :=
  [(11,118,0),(25,107,0),(15,34,0),(14,83,0),(8,67,0),(28,73,0),
   (31,43,0),(27,36,0),(47,69,0),(49,78,0),(51,74,0),(9,96,0),
   (58,79,0),(32,2,2),(32,1,2),(33,86,0),(64,16,2),(64,8,2),
   (64,4,2),(64,2,2),(64,1,2),(4488,67,1),(137,352,0),(5771,118,1),
   (5640,195,0),(6414,211,1),(6411,246,1),(6153,224,0),(128,256,0),(2312,323,0),
   (3465,608,1),(1291,1142,0),(1800,579,1),(2830,595,0),(4619,374,0),(2313,1120,0),
   (256,512,0),(128,512,0),(3336,1091,0),(5641,96,1),(4875,2166,0),(137,2144,1),
   (4878,339,0),(7179,630,0),(3726,83,1),(512,1024,0),(256,1024,0),(128,1024,0),
   (264,4163,0),(5129,4192,0),(4363,4214,1),(7432,2115,0),(7182,2131,1),(5390,1107,0),
   (1551,290,1),(1024,2048,0),(512,2048,0),(256,2048,0),(128,2048,0),(5134,4179,0),
   (4367,162,0),(4623,546,1),(2063,1058,1),(4879,2082,0),(4623,4130,0),(2048,1,2),
   (2048,4096,0),(1024,4096,0),(512,4096,0),(256,4096,0),(128,4096,0),(2959,34,1),
   (4096,32,2),(4096,16,2),(4096,8,2),(4096,4,2),(4096,2,2),(4096,1,2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem rankVerified_7_1 : rankCheck 13 14 rankRows_7_1=true := by
  decide +kernel

def rankRows_8_1 : List (ℕ × ℕ × ℕ) :=
  [(2,181,0),(14,82,0),(1,188,0),(4,248,0),(13,39,0),(24,33,0),
   (11,85,0),(6,16,0),(12,213,0),(15,20,0),(23,225,0),(37,134,0),
   (40,81,0),(44,157,0),(47,196,0),(35,66,0),(50,130,0),(59,80,0),
   (67,141,0),(54,91,0),(64,1,2),(128,64,2),(128,32,2),(128,16,2),
   (128,8,2),(128,4,2),(128,2,2),(128,1,2),(25345,444,0),(260,760,1),
   (19724,725,1),(24326,16,0),(4866,4277,0),(3076,504,0),(10242,437,1),(12033,1212,0),
   (256,512,0),(16897,4284,0),(7684,248,0),(27404,4309,1),(9734,272,1),(16898,1205,0),
   (28932,1272,0),(10242,693,1),(16385,700,0),(512,1024,0),(256,1024,0),(9217,2236,0),
   (11524,4344,1),(24844,2261,1),(20998,1040,1),(25602,181,0),(27652,8440,1),(23042,8373,1),
   (769,8380,0),(1024,2048,0),(512,2048,0),(256,2048,0),(29700,16632,1),(26630,528,1),
   (26636,469,1),(6150,8208,0),(19211,341,1),(8196,2296,0),(4098,2229,1),(2315,1109,1),
   (2048,4096,0),(1024,4096,0),(512,4096,0),(256,4096,0),(20481,188,0),(5126,2064,1),
   (12300,213,0),(27142,4112,0),(6402,16565,0),(4614,16400,1),(20747,4181,1),(16897,16572,0),
   (4096,8192,0),(2048,8192,0),(1024,8192,0),(512,8192,0),(256,8192,0),(14347,597,0),
   (20491,2133,0),(19212,8405,1),(22795,8277,1),(10252,1237,1),(23307,16469,1),(10764,16597,0),
   (13323,85,0),(8192,16384,0),(4096,16384,0),(2048,16384,0),(1024,16384,0),(512,16384,0),
   (256,16384,0),(16384,128,2),(16384,64,2),(16384,32,2),(16384,16,2),(16384,8,2),
   (16384,4,2),(16384,2,2),(16384,1,2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem rankVerified_8_1 : rankCheck 15 16 rankRows_8_1=true := by
  decide +kernel

def rankRows_8_2 : List (ℕ × ℕ × ℕ) :=
  [(1,42,0),(7,234,0),(9,180,0),(5,40,0),(10,181,0),(12,243,0),
   (11,208,0),(13,19,0),(17,195,0),(15,87,0),(18,229,0),(20,73,0),
   (21,44,0),(24,96,0),(25,224,0),(33,86,0),(34,158,0),(35,221,0),
   (67,130,0),(64,2,2),(22,141,0),(128,64,2),(128,32,2),(128,16,2),
   (128,8,2),(128,4,2),(128,2,2),(128,1,2),(23815,234,0),(13065,436,0),
   (8961,554,0),(18699,464,1),(8457,692,0),(9477,296,0),(20229,552,0),(12801,298,0),
   (256,512,0),(10759,490,1),(2825,1204,1),(18945,4138,0),(12811,4304,0),(23049,4276,0),
   (2821,2088,0),(16645,4136,1),(11009,1066,1),(512,1024,0),(256,1024,0),(19975,746,1),
   (9225,180,0),(9217,42,0),(27659,208,0),(27401,2228,0),(9221,1064,1),(3077,16424,1),
   (25345,2090,0),(1024,2048,0),(512,2048,0),(256,2048,0),(6151,1258,0),(4873,8372,1),
   (18693,8232,0),(12555,2256,0),(2058,437,1),(29191,2282,0),(25095,8426,1),(13057,8234,1),
   (2048,4096,0),(1024,4096,0),(512,4096,0),(256,4096,0),(18439,16618,0),(2569,16564,0),
   (12293,40,0),(14603,720,1),(15114,4277,1),(30727,4330,0),(29194,693,1),(18945,16426,0),
   (4096,8192,0),(2048,8192,0),(1024,8192,0),(512,8192,0),(256,8192,0),(27146,8373,0),
   (14346,1205,1),(22538,2229,1),(26891,1232,0),(25610,181,0),(24842,16565,1),(22539,8400,0),
   (21003,16592,1),(8192,16384,0),(4096,16384,0),(2048,16384,0),(1024,16384,0),(512,16384,0),
   (256,16384,0),(16384,128,2),(16384,64,2),(16384,32,2),(16384,16,2),(16384,8,2),
   (16384,4,2),(16384,2,2),(16384,1,2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem rankVerified_8_2 : rankCheck 15 16 rankRows_8_2=true := by
  decide +kernel

def rankRows_8_4 : List (ℕ × ℕ × ℕ) :=
  [(7,90,0),(10,54,0),(12,21,0),(6,200,0),(14,244,0),(1,40,0),
   (11,225,0),(15,196,0),(17,44,0),(19,67,0),(18,105,0),(26,46,0),
   (30,79,0),(23,143,0),(36,145,0),(42,69,0),(35,136,0),(64,8,2),
   (48,158,0),(31,76,0),(64,1,2),(65,188,0),(128,32,2),(128,16,2),
   (128,8,2),(128,4,2),(128,2,2),(128,1,2),(21766,200,0),(5383,90,0),
   (24833,4136,1),(16650,566,1),(15370,310,1),(26118,456,1),(1038,500,0),(27649,296,1),
   (256,512,0),(25094,2248,0),(20999,602,1),(28161,2088,0),(31242,54,0),(15626,1078,1),
   (24582,712,1),(5134,756,1),(26625,552,1),(512,1024,0),(256,1024,0),(11270,8392,0),
   (1543,1114,0),(9473,8232,1),(24842,2102,0),(1034,4150,1),(14342,1224,0),(5134,1268,1),
   (24577,1064,1),(1024,2048,0),(512,2048,0),(256,2048,0),(13830,16584,1),(2055,346,1),
   (10247,8282,1),(27914,8246,0),(26634,16438,1),(24583,2138,1),(12302,2292,1),(267,737,0),
   (2048,4096,0),(1024,4096,0),(512,4096,0),(256,4096,0),(8203,481,1),(20487,4186,0),
   (12289,40,0),(15627,2273,0),(29707,8417,0),(8198,4296,0),(17934,4340,0),(24833,16424,1),
   (4096,8192,0),(2048,8192,0),(1024,8192,0),(512,8192,0),(256,8192,0),(9483,16609,0),
   (8199,16474,0),(18699,1249,0),(11275,4321,1),(10766,8436,1),(523,225,0),(12814,16628,1),
   (29966,244,0),(8192,16384,0),(4096,16384,0),(2048,16384,0),(1024,16384,0),(512,16384,0),
   (256,16384,0),(16384,128,2),(16384,64,2),(16384,32,2),(16384,16,2),(16384,8,2),
   (16384,4,2),(16384,2,2),(16384,1,2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem rankVerified_8_4 : rankCheck 15 16 rankRows_8_4=true := by
  decide +kernel

def rankRows_9_1 : List (ℕ × ℕ × ℕ) :=
  [(2,233,0),(4,218,0),(6,259,0),(11,470,0),(19,167,0),(24,133,0),
   (16,493,0),(13,246,0),(12,178,0),(23,483,0),(20,193,0),(25,460,0),
   (28,332,0),(30,206,0),(38,216,0),(32,320,0),(33,413,0),(39,199,0),
   (35,391,0),(34,76,0),(41,70,0),(72,387,0),(42,338,0),(40,286,0),
   (128,8,2),(67,311,0),(130,378,0),(128,1,2),(256,128,2),(256,64,2),
   (256,32,2),(256,16,2),(14,256,0),(256,4,2),(256,2,2),(256,1,2),
   (18950,8451,1),(108034,233,1),(112140,178,1),(5636,218,1),(109069,2294,1),(66571,982,1),
   (9220,730,1),(109570,745,0),(125964,690,0),(512,1024,0),(123910,771,0),(89090,1257,0),
   (93196,4274,0),(5124,4314,1),(31757,246,1),(19467,8662,0),(104452,1242,1),(31746,4329,0),
   (112652,1202,1),(1024,2048,0),(512,2048,0),(34310,33027,0),(14338,2281,0),(116748,8370,0),
   (89092,8410,1),(92173,758,1),(101387,1494,0),(16388,2266,1),(1026,8425,0),(49164,2226,1),
   (2048,4096,0),(1024,4096,0),(512,4096,0),(4102,259,1),(67586,16617,1),(105484,16562,0),
   (126980,65754,0),(28685,1270,1),(58891,4566,1),(57350,1283,0),(97282,33001,0),(52236,32946,0),
   (4096,8192,0),(2048,8192,0),(1024,8192,0),(512,8192,0),(57350,2307,1),(50182,16643,1),
   (127502,768,1),(65542,4355,1),(123405,4342,1),(68619,66006,1),(105476,32986,1),(14338,65769,1),
   (21518,1280,0),(8192,16384,0),(4096,16384,0),(2048,16384,0),(1024,16384,0),(512,16384,0),
   (116235,2518,1),(107526,65795,0),(9742,2304,0),(118795,470,1),(57357,8438,1),(39948,65714,1),
   (4,16602,1),(116235,16854,0),(75789,16630,0),(16384,32768,0),(8192,32768,0),(4096,32768,0),
   (2048,32768,0),(1024,32768,0),(512,32768,0),(101899,33238,1),(45582,4352,0),(82446,8448,1),
   (10765,33014,1),(123406,16640,1),(75278,33024,1),(32768,4,2),(57358,65792,1),(51214,256,1),
   (32768,65536,0),(16384,65536,0),(8192,65536,0),(4096,65536,0),(2048,65536,0),(1024,65536,0),
   (512,65536,0),(65536,256,2),(113165,65782,0),(65536,64,2),(65536,32,2),(65536,16,2),
   (65536,8,2),(65536,4,2),(65536,2,2),(65536,1,2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem rankVerified_9_1 : rankCheck 17 18 rankRows_9_1=true := by
  decide +kernel

def rankRows_10_1 : List (ℕ × ℕ × ℕ) :=
  [(3,885,0),(6,858,0),(1,236,0),(5,619,0),(11,609,0),(7,850,0),
   (13,982,0),(12,390,0),(18,482,0),(15,771,0),(17,363,0),(14,822,0),
   (20,550,0),(21,615,0),(26,225,0),(39,732,0),(28,234,0),(30,871,0),
   (40,78,0),(34,902,0),(31,271,0),(74,688,0),(35,642,0),(47,666,0),
   (45,213,0),(54,223,0),(51,475,0),(56,203,0),(129,852,0),(69,318,0),
   (53,797,0),(48,537,0),(79,827,0),(257,552,0),(130,578,0),(256,1,2),
   (512,256,2),(512,128,2),(512,64,2),(512,32,2),(512,16,2),(512,8,2),
   (512,4,2),(512,2,2),(512,1,2),(312323,1909,0),(82949,1643,1),(21505,2284,0),
   (128012,1414,1),(254982,9050,0),(52237,2006,0),(173063,1874,1),(246789,8811,0),(259075,4981,1),
   (143361,1260,0),(1024,2048,0),(501763,885,0),(321541,619,0),(445441,8428,0),(178188,390,0),
   (321542,858,0),(431117,3030,1),(329735,850,0),(299013,2667,0),(229379,2933,0),(62465,4332,0),
   (2048,4096,0),(1024,4096,0),(339971,9077,1),(69637,17003,1),(288769,262380,0),(17420,4486,0),
   (28678,2906,0),(135181,9174,0),(21511,9042,0),(303109,4715,0),(9219,263029,1),(169985,16620,0),
   (4096,8192,0),(2048,8192,0),(1024,8192,0),(237571,33653,1),(253957,33387,0),(422913,33004,0),
   (106508,2438,0),(86022,17242,1),(450573,982,0),(1031,2898,0),(259077,66155,0),(356355,131957,0),
   (265217,131308,0),(8192,16384,0),(4096,16384,0),(2048,16384,0),(1024,16384,0),(311299,17269,0),
   (205829,131691,0),(37895,33618,1),(500748,16774,1),(81926,1882,1),(214029,66518,1),(69639,262994,1),
   (193542,66394,0),(307206,4954,0),(98311,17234,0),(16384,32768,0),(8192,32768,0),(4096,32768,0),
   (2048,32768,0),(1024,32768,0),(401411,66421,0),(74758,131930,0),(73735,4946,0),(271372,262534,1),
   (78855,66386,1),(251917,5078,0),(508935,131922,1),(333835,1633,1),(151563,16993,1),(380939,2657,0),
   (32768,65536,0),(16384,65536,0),(8192,65536,0),(4096,65536,0),(2048,65536,0),(1024,65536,0),
   (221190,33626,0),(449547,609,0),(65537,236,0),(434188,8582,0),(452619,33377,0),(263181,132054,1),
   (8203,4705,1),(446469,262763,0),(184326,263002,0),(1,65772,0),(65536,131072,0),(32768,131072,0),
   (16384,131072,0),(8192,131072,0),(4096,131072,0),(2048,131072,0),(1024,131072,0),(493579,262753,0),
   (155659,131681,0),(503820,33158,0),(267276,65926,0),(36875,8801,0),(427021,33750,1),(399371,66145,1),
   (201740,131462,0),(295949,17366,1),(148493,263126,0),(131072,262144,0),(65536,262144,0),(32768,262144,0),
   (16384,262144,0),(8192,262144,0),(4096,262144,0),(2048,262144,0),(1024,262144,0),(262144,512,2),
   (262144,256,2),(262144,128,2),(262144,64,2),(262144,32,2),(262144,16,2),(262144,8,2),
   (262144,4,2),(262144,2,2),(262144,1,2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem rankVerified_10_1 : rankCheck 19 20 rankRows_10_1=true := by
  decide +kernel

def rankRows_10_2 : List (ℕ × ℕ × ℕ) :=
  [(1,134,0),(2,44,0),(4,843,0),(5,386,0),(8,694,0),(9,55,0),
   (10,65,0),(12,22,0),(14,946,0),(13,16,0),(18,742,0),(17,265,0),
   (7,931,0),(21,844,0),(19,557,0),(32,722,0),(20,655,0),(42,262,0),
   (27,237,0),(30,1003,0),(45,773,0),(67,942,0),(47,344,0),(33,200,0),
   (43,730,0),(53,731,0),(56,715,0),(54,448,0),(128,303,0),(80,318,0),
   (58,600,0),(64,516,0),(88,131,0),(133,782,0),(256,2,2),(257,620,0),
   (512,256,2),(512,128,2),(512,64,2),(512,32,2),(512,16,2),(512,8,2),
   (512,4,2),(512,2,2),(512,1,2),(349188,843,0),(191493,386,0),(72705,134,0),
   (68615,1955,1),(87042,44,0),(404488,694,0),(407560,1718,1),(376836,1867,1),(2,1068,0),
   (430081,1158,1),(1024,2048,0),(317444,9035,0),(120837,33154,0),(325633,8326,1),(492551,2979,0),
   (38914,8236,0),(108552,8886,0),(442376,2742,0),(81924,2891,1),(86018,2092,0),(163841,2182,1),
   (2048,4096,0),(1024,4096,0),(167940,17227,0),(479237,1410,1),(479233,4230,1),(54279,33699,1),
   (356354,16428,1),(241672,4790,1),(430088,17078,1),(376836,4939,1),(196610,4140,0),(51201,262278,0),
   (4096,8192,0),(2048,8192,0),(1024,8192,0),(223236,66379,0),(172037,2434,0),(204801,16518,0),
   (122887,931,0),(456706,32812,1),(362504,33462,0),(483336,66230,0),(497668,33611,1),(296967,5027,1),
   (210945,131206,1),(8192,16384,0),(4096,16384,0),(2048,16384,0),(1024,16384,0),(126981,4482,1),
   (333829,131458,0),(45061,262530,0),(149511,17315,0),(45058,65580,0),(475144,131766,1),(10249,16439,1),
   (430084,131915,1),(165890,131116,1),(348165,8578,1),(16384,32768,0),(8192,32768,0),(4096,32768,0),
   (2048,32768,0),(1024,32768,0),(249861,16770,0),(280583,132003,0),(317447,66467,1),(133127,9123,0),
   (237576,262838,1),(337929,2103,1),(409609,1079,1),(217097,4151,1),(493577,32823,1),(65537,32902,1),
   (32768,65536,0),(16384,65536,0),(8192,65536,0),(4096,65536,0),(2048,65536,0),(1024,65536,0),
   (157700,262987,0),(333831,263075,1),(28681,65591,0),(358409,262199,1),(473090,262188,0),(505865,8247,1),
   (94217,131127,0),(393221,65922,0),(284682,1089,0),(1,65670,0),(65536,131072,0),(32768,131072,0),
   (16384,131072,0),(8192,131072,0),(4096,131072,0),(2048,131072,0),(1024,131072,0),(112650,16449,0),
   (268298,4161,0),(103433,55,0),(14346,2113,0),(276490,32833,0),(122890,65601,0),(235530,8257,1),
   (296970,131137,0),(508938,65,0),(380938,262209,1),(131072,262144,0),(65536,262144,0),(32768,262144,0),
   (16384,262144,0),(8192,262144,0),(4096,262144,0),(2048,262144,0),(1024,262144,0),(262144,512,2),
   (262144,256,2),(262144,128,2),(262144,64,2),(262144,32,2),(262144,16,2),(262144,8,2),
   (262144,4,2),(262144,2,2),(262144,1,2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem rankVerified_10_2 : rankCheck 19 20 rankRows_10_2=true := by
  decide +kernel

def rankRows_10_3 : List (ℕ × ℕ × ℕ) :=
  [(1,106,0),(13,966,0),(5,1001,0),(7,241,0),(14,132,0),(17,98,0),
   (12,400,0),(20,169,0),(18,772,0),(21,299,0),(24,808,0),(37,897,0),
   (23,233,0),(25,419,0),(26,237,0),(36,988,0),(41,465,0),(47,962,0),
   (45,976,0),(38,221,0),(49,212,0),(73,952,0),(50,460,0),(52,909,0),
   (53,454,0),(60,735,0),(71,519,0),(54,287,0),(145,867,0),(66,265,0),
   (72,784,0),(68,257,0),(256,610,0),(129,554,0),(256,2,2),(256,1,2),
   (512,256,2),(512,128,2),(512,64,2),(56,512,0),(512,16,2),(512,8,2),
   (512,4,2),(512,2,2),(512,1,2),(394245,2025,0),(508940,400,0),(396295,1265,1),
   (349185,2154,1),(441357,966,0),(308238,132,0),(210956,1424,0),(396293,3049,1),(33799,4337,0),
   (331777,1130,0),(1024,2048,0),(124933,17385,1),(63500,2448,0),(158727,8433,0),(215041,106,0),
   (284685,1990,0),(428046,1156,1),(395276,8592,1),(459781,33769,1),(8199,2289,0),(70657,4202,1),
   (2048,4096,0),(1024,4096,0),(20485,1001,0),(471052,4496,0),(413703,241,0),(295937,131178,1),
   (446477,3014,1),(430094,2180,1),(512012,16784,0),(221189,5097,1),(198663,33009,1),(46081,16490,0),
   (4096,8192,0),(2048,8192,0),(1024,8192,0),(303109,9193,0),(522252,131472,1),(265223,16625,1),
   (139265,8298,1),(40973,9158,0),(256014,32900,1),(165900,33168,0),(117765,66537,0),(73735,131313,1),
   (106509,33734,0),(8192,16384,0),(4096,16384,0),(2048,16384,0),(1024,16384,0),(493573,132073,0),
   (202764,262544,1),(313351,65777,0),(413709,5062,0),(276493,263110,0),(251918,8324,0),(120845,66502,0),
   (467975,262385,0),(432142,4228,0),(176129,262250,0),(16384,32768,0),(8192,32768,0),(4096,32768,0),
   (2048,32768,0),(1024,32768,0),(421901,17350,1),(67596,65936,0),(98318,16516,1),(229389,132038,1),
   (454670,65668,0),(49166,131204,1),(81934,262276,0),(380945,1122,0),(81937,2146,0),(65537,32874,1),
   (32768,65536,0),(16384,65536,0),(8192,65536,0),(4096,65536,0),(2048,65536,0),(1024,65536,0),
   (196625,4194,1),(92177,65634,1),(458769,16482,1),(59409,131170,0),(8209,32866,0),(276497,8290,1),
   (323601,262242,1),(326673,98,0),(167954,2820,0),(1,65642,0),(65536,131072,0),(32768,131072,0),
   (16384,131072,0),(8192,131072,0),(4096,131072,0),(2048,131072,0),(1024,131072,0),(100357,263145,0),
   (389138,8964,1),(399378,1796,0),(321554,17156,0),(436242,4868,0),(518162,262916,0),(77842,33540,0),
   (466962,66308,1),(376850,131844,1),(482322,772,0),(131072,262144,0),(65536,262144,0),(32768,262144,0),
   (16384,262144,0),(8192,262144,0),(4096,262144,0),(2048,262144,0),(1024,262144,0),(262144,512,2),
   (262144,256,2),(262144,128,2),(262144,64,2),(262144,32,2),(262144,16,2),(262144,8,2),
   (262144,4,2),(262144,2,2),(262144,1,2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem rankVerified_10_3 : rankCheck 19 20 rankRows_10_3=true := by
  decide +kernel

def rankRows_11_1 : List (ℕ × ℕ × ℕ) :=
  [(7,217,0),(3,924,0),(17,874,0),(5,856,0),(4,419,0),(8,1490,0),
   (13,1205,0),(10,519,0),(2,1744,0),(22,1958,0),(19,1089,0),(16,1165,0),
   (21,355,0),(25,100,0),(23,740,0),(37,1622,0),(24,581,0),(33,1437,0),
   (30,1962,0),(57,1045,0),(26,931,0),(64,899,0),(38,1152,0),(41,1990,0),
   (68,661,0),(39,133,0),(70,1333,0),(43,1753,0),(129,1400,0),(81,1852,0),
   (50,1737,0),(76,279,0),(82,1188,0),(88,169,0),(90,437,0),(93,1929,0),
   (256,636,0),(132,890,0),(89,672,0),(98,1169,0),(97,1584,0),(137,1047,0),
   (257,1646,0),(513,1143,0),(512,1,2),(1024,512,2),(1024,256,2),(1024,128,2),
   (1024,64,2),(1024,32,2),(1024,16,2),(1024,8,2),(1024,4,2),(1024,2,2),
   (1024,1,2),(1460226,1744,1),(1660931,924,1),(1304580,8611,1),(1484805,2904,1),(1284104,3538,0),
   (264202,4615,0),(124935,217,1),(104456,9682,0),(65540,2467,1),(950274,3792,1),(536579,2972,1),
   (2048,4096,0),(806914,18128,1),(1798147,5020,0),(1388548,419,1),(454661,856,1),(626696,17874,1),
   (153610,8711,1),(634887,32985,1),(933896,5586,0),(1720324,4515,0),(1769474,5840,0),(1683459,17308,1),
   (4096,8192,0),(2048,8192,0),(8194,67280,0),(331779,33692,1),(1744900,16803,1),(378885,4952,1),
   (679944,1490,1),(1318922,519,1),(417799,8409,1),(1411080,34258,0),(92164,524707,0),(2,9936,1),
   (2031619,9116,1),(8192,16384,0),(4096,16384,0),(2048,16384,0),(1511426,34512,1),(573443,66460,1),
   (1892356,131491,0),(559109,66392,1),(1329162,16903,0),(202762,33287,1),(49159,4313,1),(1511432,1050066,1),
   (1548292,33187,0),(913410,132816,0),(1159171,263068,1),(16384,32768,0),(8192,32768,0),(4096,32768,0),
   (2048,32768,0),(618498,526032,1),(872451,131996,0),(1105925,9048,1),(616453,131928,0),(1837064,263634,0),
   (1409034,131591,0),(1146887,2265,0),(1017864,132562,1),(1851396,262563,0),(1945602,1050320,0),(753667,525212,1),
   (32768,65536,0),(16384,65536,0),(8192,65536,0),(4096,65536,0),(2048,65536,0),(1507338,2567,0),
   (57349,1049432,1),(876549,17240,0),(1943557,33624,1),(2035722,66055,1),(1087501,3253,0),(1499143,16601,0),
   (1048584,67026,1),(4,65955,1),(999427,1049500,0),(1353733,525144,1),(65536,131072,0),(32768,131072,0),
   (16384,131072,0),(8192,131072,0),(4096,131072,0),(2048,131072,0),(1441794,263888,0),(1656837,263000,1),
   (2007044,1048995,1),(917511,262361,1),(903178,262663,0),(593930,524807,1),(1507335,65753,0),(299018,1049095,0),
   (528391,131289,1),(1347591,1048793,0),(1185805,5301,0),(131072,262144,0),(65536,262144,0),(32768,262144,0),
   (16384,262144,0),(8192,262144,0),(4096,262144,0),(2048,262144,0),(382989,9397,1),(483335,524505,1),
   (1546253,33973,0),(217101,17589,1),(1806349,132277,0),(657421,263349,0),(1542157,525493,0),(1808397,1049781,1),
   (16,3213,1),(1196045,66741,0),(1499152,9357,0),(262144,524288,0),(131072,524288,0),(65536,524288,0),
   (32768,524288,0),(16384,524288,0),(8192,524288,0),(4096,524288,0),(2048,524288,0),(1228816,5261,1),
   (1630221,1205,1),(1114128,33933,0),(544784,132237,1),(483344,17549,1),(1204240,263309,0),(1777680,1049741,0),
   (8,525778,1),(1388560,66701,1),(524288,2,2),(1454096,525453,1),(524288,1048576,0),(262144,1048576,0),
   (131072,1048576,0),(65536,1048576,0),(32768,1048576,0),(16384,1048576,0),(8192,1048576,0),(4096,1048576,0),
   (2048,1048576,0),(1048576,1024,2),(1048576,512,2),(1048576,256,2),(739344,1165,1),(1048576,64,2),
   (1048576,32,2),(1048576,16,2),(1048576,8,2),(1048576,4,2),(1048576,2,2),(1048576,1,2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem rankVerified_11_1 : rankCheck 21 22 rankRows_11_1=true := by
  decide +kernel

def rankRows_12_1 : List (ℕ × ℕ × ℕ) :=
  [(1,70,0),(5,2603,0),(3,3217,0),(14,4006,0),(8,2642,0),(13,1969,0),
   (19,1647,0),(17,2218,0),(18,3594,0),(10,503,0),(26,3174,0),(28,2892,0),
   (31,1357,0),(34,2256,0),(23,3629,0),(45,4042,0),(35,3274,0),(39,1300,0),
   (44,2121,0),(49,2069,0),(51,3660,0),(64,3512,0),(48,152,0),(47,926,0),
   (53,3994,0),(52,403,0),(54,332,0),(50,2246,0),(128,383,0),(68,314,0),
   (55,67,0),(56,852,0),(12,1280,0),(57,2836,0),(58,3862,0),(59,3794,0),
   (260,3764,0),(130,1615,0),(76,2977,0),(60,146,0),(72,1304,0),(61,1426,0),
   (73,3463,0),(131,3627,0),(74,3255,0),(512,1279,0),(257,3189,0),(134,2571,0),
   (80,1839,0),(81,1952,0),(84,3736,0),(258,2191,0),(1024,4,2),(524,2173,0),
   (1024,1,2),(1028,2147,0),(2048,512,2),(2048,256,2),(2048,128,2),(2048,64,2),
   (2048,32,2),(2048,16,2),(2048,8,2),(2048,4,2),(2048,2,2),(2048,1,2),
   (1871875,3217,0),(1396741,6699,1),(3624972,1280,0),(1052682,503,0),(5107725,1969,0),(4009985,16454,0),
   (561160,2642,0),(3104785,6314,1),(6995976,6738,0),(7917573,10795,1),(5947395,7313,0),(2490369,4166,0),
   (4096,8192,0),(2023427,11409,0),(2629637,2603,0),(7184396,5376,0),(5103626,4599,1),(2924557,6065,0),
   (827393,32838,0),(4022280,10834,1),(4636689,10410,1),(1040392,19026,1),(2019333,18987,0),(3694595,19601,1),
   (2686977,8262,0),(8192,16384,0),(4096,16384,0),(7905283,35985,0),(5443589,35371,1),(2744332,9472,1),
   (6307850,16887,1),(475149,133041,1),(348161,262214,0),(7675912,68178,1),(2170897,18602,0),(5922824,35410,0),
   (1556485,68139,1),(5038083,68753,1),(2043905,65606,0),(16384,32768,0),(8192,32768,0),(4096,32768,0),
   (5660675,134289,1),(2768901,133675,0),(3285004,66816,1),(6062090,8695,0),(2498573,18353,0),(3768321,131142,0),
   (1826824,133714,1),(2015249,34986,1),(6848520,526930,0),(2265093,264747,1),(507907,2100369,1),(1753089,2097222,0),
   (32768,65536,0),(16384,65536,0),(8192,65536,0),(4096,65536,0),(2842627,265361,0),(6881285,1051179,1),
   (2023436,34048,0),(6537226,66039,0),(7315469,10161,0),(5169160,4196946,1),(1359882,524791,1),(7028753,67754,1),
   (7880712,1051218,1),(6230021,4196907,1),(6103043,4197521,1),(7741450,131575,1),(65536,131072,0),(32768,131072,0),
   (16384,131072,0),(8192,131072,0),(4096,131072,0),(5857283,1051793,1),(4755461,2099755,0),(7995404,17664,0),
   (4956170,33271,0),(6520845,34737,0),(1966081,1048646,0),(6160392,264786,0),(6578193,133290,0),(8118280,2099794,1),
   (6344709,526891,0),(5513226,262647,0),(2936833,524358,0),(131072,262144,0),(65536,262144,0),(32768,262144,0),
   (16384,262144,0),(8192,262144,0),(4096,262144,0),(6029315,527505,0),(4816906,1049079,0),(6062092,132352,1),
   (475148,263424,1),(3227661,264113,1),(1753100,525568,0),(6496268,1049856,1),(7602193,264362,1),(794634,2097655,0),
   (3014668,2098432,1),(1384461,67505,0),(6348813,2099121,1),(262144,524288,0),(131072,524288,0),(65536,524288,0),
   (32768,524288,0),(16384,524288,0),(8192,524288,0),(4096,524288,0),(4931596,4195584,0),(4210701,526257,0),
   (851981,1050545,0),(3670026,4194807,1),(925710,12198,0),(868366,8102,0),(1171470,266150,1),(3645457,526506,0),
   (4726797,4196273,0),(3956750,20390,0),(57358,135078,0),(2334734,36774,1),(524288,1048576,0),(262144,1048576,0),
   (131072,1048576,0),(65536,1048576,0),(32768,1048576,0),(16384,1048576,0),(8192,1048576,0),(4096,1048576,0),
   (1761294,528294,1),(4866062,2101158,0),(2727950,69542,0),(7184398,1052582,0),(5349393,2099370,0),(5279761,2218,0),
   (1097742,4198310,0),(1581073,1050794,0),(7643153,4196522,1),(4497426,7690,0),(4882450,11786,1),(73746,19978,0),
   (1048576,2097152,0),(524288,2097152,0),(262144,2097152,0),(131072,2097152,0),(65536,2097152,0),(32768,2097152,0),
   (16384,2097152,0),(8192,2097152,0),(4096,2097152,0),(3117070,4006,0),(1703954,265738,0),(8167442,36362,1),
   (5455890,69130,0),(1343506,134666,1),(5165074,3594,0),(2097152,32,2),(6602770,527882,1),(6938642,2100746,1),
   (2097152,4,2),(7512082,1052170,1),(606226,4197898,0),(2097152,4194304,0),(1048576,4194304,0),(524288,4194304,0),
   (262144,4194304,0),(131072,4194304,0),(65536,4194304,0),(32768,4194304,0),(16384,4194304,0),(8192,4194304,0),
   (4096,4194304,0),(4194304,2048,2),(4194304,1024,2),(4194304,512,2),(4194304,256,2),(4194304,128,2),
   (4194305,70,0),(4194304,32,2),(4194304,16,2),(4194304,8,2),(4194304,4,2),(4194304,2,2),
   (1,4194374,0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem rankVerified_12_1 : rankCheck 23 24 rankRows_12_1=true := by
  decide +kernel

def rankRows_12_2 : List (ℕ × ℕ × ℕ) :=
  [(1,294,0),(4,1771,0),(5,3545,0),(12,2433,0),(14,2678,0),(9,52,0),
   (11,1936,0),(15,385,0),(13,3077,0),(17,417,0),(18,1957,0),(19,2538,0),
   (20,172,0),(22,2956,0),(24,2439,0),(33,734,0),(27,1516,0),(25,3364,0),
   (26,3465,0),(31,3275,0),(34,1436,0),(65,183,0),(35,1990,0),(39,3098,0),
   (41,2839,0),(40,145,0),(38,2076,0),(47,271,0),(131,822,0),(71,3902,0),
   (60,2397,0),(45,580,0),(48,3410,0),(62,216,0),(66,1679,0),(70,3608,0),
   (257,3748,0),(129,3704,0),(72,1810,0),(82,1083,0),(78,388,0),(81,2817,0),
   (91,952,0),(84,128,0),(86,3226,0),(513,3498,0),(266,683,0),(149,3868,0),
   (135,1308,0),(89,1043,0),(87,419,0),(1029,2357,0),(256,2191,0),(1024,2,2),
   (518,1077,0),(2048,1024,2),(2048,512,2),(2048,256,2),(2048,128,2),(2048,64,2),
   (2048,32,2),(2048,16,2),(2048,8,2),(2048,4,2),(2048,2,2),(2048,1,2),
   (364549,3545,0),(6344708,132843,0),(5386252,2433,0),(4952065,16678,1),(5246989,7173,0),(1798155,1936,0),
   (3969033,8244,0),(5246993,8609,0),(2785289,4148,1),(1490948,5867,0),(7421963,6032,0),(2293761,4390,1),
   (4096,8192,0),(1056773,7641,1),(3973124,1771,0),(5005324,6529,1),(1777665,294,0),(7086093,3077,0),
   (1875979,67472,1),(5775369,52,0),(4792337,16801,0),(7196681,16436,0),(3817476,9963,1),(2834443,10128,0),
   (4308993,8486,0),(8192,16384,0),(4096,16384,0),(8339461,11737,1),(3149828,526059,1),(2998284,10625,1),
   (7651329,33062,0),(2773005,19461,0),(4931595,34704,0),(868361,32820,1),(2007057,33185,0),(2756617,65588,1),
   (5636100,18155,0),(98315,18320,1),(7933953,65830,1),(16384,32768,0),(8192,32768,0),(4096,32768,0),
   (253957,36313,1),(3375108,34539,1),(294924,18817,1),(1261569,131366,0),(3375117,11269,0),(4087819,264080,1),
   (4423689,131124,1),(5615633,524705,0),(5853193,262196,1),(8093700,263915,1),(4448267,2099088,0),(315393,262438,1),
   (32768,65536,0),(16384,65536,0),(8192,65536,0),(4096,65536,0),(1646597,69081,0),(4784132,67307,0),
   (778252,35201,1),(3686401,524582,1),(6590477,134149,0),(8364043,133008,0),(3948553,524340,1),(6098961,4513,1),
   (5885961,1048628,1),(2293764,1050347,1),(5988363,526224,1),(4788225,1048870,0),(65536,131072,0),(32768,131072,0),
   (16384,131072,0),(8192,131072,0),(4096,131072,0),(8331269,134617,0),(6455300,4196075,1),(1261580,264577,0),
   (5816325,527833,1),(2461709,68613,0),(3801099,1050512,0),(4636681,2097204,1),(6238225,2097569,1),(524300,133505,1),
   (1662981,265689,0),(2261006,10870,1),(3932165,19929,0),(131072,262144,0),(65536,262144,0),(32768,262144,0),
   (16384,262144,0),(8192,262144,0),(4096,262144,0),(7045125,1052121,1),(7307268,2098923,1),(1204236,2099585,0),
   (4055051,4196240,1),(6180877,35845,0),(3280909,1051653,1),(3637260,67969,0),(339985,65953,1),(8101900,526721,0),
   (4276229,2100697,0),(6537230,35446,1),(1605637,4197849,0),(262144,524288,0),(131072,524288,0),(65536,524288,0),
   (32768,524288,0),(16384,524288,0),(8192,524288,0),(4096,524288,0),(2441229,265221,1),(213004,1051009,1),
   (2822157,2100229,0),(2433038,6774,1),(8241165,527365,0),(3948558,68214,0),(5984265,4194356,1),(2326545,4194721,0),
   (2523150,133750,1),(802829,4197381,0),(6004750,19062,1),(3276814,4196982,1),(524288,1048576,0),(262144,1048576,0),
   (131072,1048576,0),(65536,1048576,0),(32768,1048576,0),(16384,1048576,0),(8192,1048576,0),(4096,1048576,0),
   (5242892,4196737,0),(1761294,264822,1),(1724430,2678,0),(4890638,526966,0),(2117647,4481,1),(5816335,131457,1),
   (6504462,1051254,1),(4657169,262561,0),(3145743,16769,0),(1867791,33153,0),(4268047,262529,1),(2699279,8577,0),
   (1048576,2097152,0),(524288,2097152,0),(262144,2097152,0),(131072,2097152,0),(65536,2097152,0),(32768,2097152,0),
   (16384,2097152,0),(8192,2097152,0),(4096,2097152,0),(8249358,2099830,0),(7647247,65921,1),(4751375,1048961,0),
   (3747855,524673,1),(7454735,2097537,1),(5611535,4194689,1),(2097152,32,2),(2818065,131489,1),(7208975,385,0),
   (2097152,4,2),(5357585,417,0),(4194305,2097446,0),(2097152,4194304,0),(1048576,4194304,0),(524288,4194304,0),
   (262144,4194304,0),(131072,4194304,0),(65536,4194304,0),(32768,4194304,0),(16384,4194304,0),(8192,4194304,0),
   (4096,4194304,0),(4194304,2048,2),(4194304,1024,2),(4194304,512,2),(4194304,256,2),(4194304,128,2),
   (7217169,1048993,1),(4194304,32,2),(4194304,16,2),(4194304,8,2),(4194304,4,2),(4194304,2,2),
   (1,4194598,0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem rankVerified_12_2 : rankCheck 23 24 rankRows_12_2=true := by
  decide +kernel

def rankRows_12_3 : List (ℕ × ℕ × ℕ) :=
  [(2,2189,0),(17,2315,0),(6,2499,0),(13,2996,0),(5,2034,0),(12,3201,0),
   (14,1488,0),(19,3973,0),(16,323,0),(18,2479,0),(43,336,0),(31,2438,0),
   (7,3552,0),(21,3938,0),(1,352,0),(32,837,0),(36,1359,0),(30,1678,0),
   (26,495,0),(29,3300,0),(34,3404,0),(69,948,0),(42,3014,0),(37,591,0),
   (35,2828,0),(39,2318,0),(46,785,0),(45,3470,0),(128,299,0),(71,3903,0),
   (60,2511,0),(48,3530,0),(52,410,0),(61,1435,0),(47,657,0),(63,3996,0),
   (257,721,0),(132,2829,0),(70,3609,0),(72,522,0),(79,1169,0),(75,1853,0),
   (81,3233,0),(77,2845,0),(84,3608,0),(517,3331,0),(259,3121,0),(131,3357,0),
   (136,3873,0),(86,2447,0),(88,2855,0),(265,2604,0),(1024,4,2),(514,2145,0),
   (1025,2161,0),(2048,1024,2),(2048,512,2),(2048,256,2),(2048,128,2),(2048,64,2),
   (2048,32,2),(2048,16,2),(2048,8,2),(2048,4,2),(2048,2,2),(2048,1,2),
   (3862530,2189,0),(2813957,2034,0),(7213063,7648,0),(4468737,16736,1),(3166221,7092,0),(1429518,5584,0),
   (3993606,2499,0),(495632,4419,1),(2895884,7297,0),(2039813,6130,0),(5103618,6285,0),(6946817,4448,0),
   (4096,8192,0),(5103618,10381,0),(253957,10226,1),(401415,3552,0),(3825665,8544,0),(3973133,2996,0),
   (24590,1488,0),(7839750,18883,0),(7929872,8515,1),(8069132,11393,0),(4317189,18418,0),(6250498,18573,0),
   (3284993,33120,0),(8192,16384,0),(4096,16384,0),(7806978,67725,0),(4341765,34802,1),(7028743,11744,0),
   (3596289,65888,1),(5160973,11188,1),(8032270,9680,1),(901126,6595,0),(1642512,16707,0),(2822156,19585,1),
   (6873093,264178,1),(4612098,34957,1),(3207169,262496,1),(16384,32768,0),(8192,32768,0),(4096,32768,0),
   (6520834,264333,0),(4423685,2099186,0),(2392071,134624,0),(7512065,1048928,0),(6848525,1051572,0),(3391502,34256,1),
   (1867782,35267,0),(3026960,33091,0),(6782988,35969,1),(3948549,67570,1),(1327106,133261,1),(1900550,10691,0),
   (32768,65536,0),(16384,65536,0),(8192,65536,0),(4096,65536,0),(2031618,1050765,1),(1638405,1050610,0),
   (7258119,265696,1),(2555905,352,0),(5177357,19380,1),(8310798,17872,0),(2744326,133571,1),(5705744,65859,1),
   (4816908,68737,1),(1589253,133106,1),(7151618,2099341,0),(581633,131424,0),(65536,131072,0),(32768,131072,0),
   (16384,131072,0),(8192,131072,0),(4096,131072,0),(7700482,526477,0),(4153350,68035,1),(5586951,19936,0),
   (548870,1051075,0),(1114125,265140,1),(2949134,525776,0),(6307852,3201,0),(8134672,131395,1),(7569420,134273,1),
   (5783557,526322,1),(4669442,4196493,0),(4366342,264643,1),(131072,262144,0),(65536,262144,0),(32768,262144,0),
   (16384,262144,0),(8192,262144,0),(4096,262144,0),(3883014,526787,1),(3514374,4196803,1),(2183175,36320,1),
   (7077889,524640,1),(4456461,68532,0),(7688206,132560,0),(1835014,2099651,0),(4325392,262467,1),(5799948,265345,0),
   (2826245,4196338,1),(5885959,527840,1),(2752524,527489,1),(262144,524288,0),(131072,524288,0),(65536,524288,0),
   (32768,524288,0),(16384,524288,0),(8192,524288,0),(4096,524288,0),(3227655,69088,1),(5193735,1052128,1),
   (8130567,4197856,0),(4304908,2100353,1),(4653069,35764,1),(3018766,67024,0),(8343559,2100704,1),(4001808,524611,1),
   (7778316,1051777,1),(7835660,4197505,0),(1216526,2098640,0),(2641933,134068,1),(524288,1048576,0),(262144,1048576,0),
   (131072,1048576,0),(65536,1048576,0),(32768,1048576,0),(16384,1048576,0),(8192,1048576,0),(4096,1048576,0),
   (6246413,527284,1),(3948557,2100148,1),(6049806,4195792,1),(1490957,4197300,0),(4227086,1050064,0),(761872,4194627,0),
   (5578768,1048899,1),(6357008,2097475,1),(5914640,323,0),(6836241,10507,1),(5750801,6411,1),(3637262,263632,0),
   (1048576,2097152,0),(524288,2097152,0),(262144,2097152,0),(131072,2097152,0),(65536,2097152,0),(32768,2097152,0),
   (16384,2097152,0),(8192,2097152,0),(4096,2097152,0),(4849681,18699,0),(1966097,133387,0),(6537233,35083,1),
   (4636689,264459,1),(6324241,526603,1),(3543057,67851,0),(2097152,32,2),(1146897,1050891,1),(4767761,2099467,1),
   (2097152,4,2),(1769489,4196619,1),(4194305,2097504,0),(2097152,4194304,0),(1048576,4194304,0),(524288,4194304,0),
   (262144,4194304,0),(131072,4194304,0),(65536,4194304,0),(32768,4194304,0),(16384,4194304,0),(8192,4194304,0),
   (4096,4194304,0),(4194304,2048,2),(4194304,1024,2),(4194304,512,2),(4194304,256,2),(4194304,128,2),
   (499729,2315,0),(4194304,32,2),(4194304,16,2),(4194304,8,2),(4194304,4,2),(4194304,2,2),
   (1,4194656,0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem rankVerified_12_3 : rankCheck 23 24 rankRows_12_3=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem rankSamples_7_1 :
    packedSampleCheck 13 (packedReference 7 131 1 0) (rankObserved rankRows_7_1)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem rankSamples_8_1 :
    packedSampleCheck 15 (packedReference 8 283 1 0) (rankObserved rankRows_8_1)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem rankSamples_8_2 :
    packedSampleCheck 15 (packedReference 8 283 2 1) (rankObserved rankRows_8_2)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem rankSamples_8_4 :
    packedSampleCheck 15 (packedReference 8 283 4 2) (rankObserved rankRows_8_4)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem rankSamples_9_1 :
    packedSampleCheck 17 (packedReference 9 529 1 0) (rankObserved rankRows_9_1)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem rankSamples_10_1 :
    packedSampleCheck 19 (packedReference 10 1033 1 0) (rankObserved rankRows_10_1)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem rankSamples_10_2 :
    packedSampleCheck 19 (packedReference 10 1033 2 1) (rankObserved rankRows_10_2)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem rankSamples_10_3 :
    packedSampleCheck 19 (packedReference 10 1033 3 0) (rankObserved rankRows_10_3)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem rankSamples_11_1 :
    packedSampleCheck 21 (packedReference 11 2053 1 0) (rankObserved rankRows_11_1)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem rankSamples_12_1 :
    packedSampleCheck 23 (packedReference 12 4179 1 0) (rankObserved rankRows_12_1)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem rankSamples_12_2 :
    packedSampleCheck 23 (packedReference 12 4179 2 1) (rankObserved rankRows_12_2)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem rankSamples_12_3 :
    packedSampleCheck 23 (packedReference 12 4179 3 0) (rankObserved rankRows_12_3)=true := by
  decide +kernel

-- Read a packed upper triangle in the exterior square of the actual domain.
section RankDecoding
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

def rankDecode (b : ℕ → V) : ℕ → ℕ → ExteriorAlgebra.exteriorPower (ZMod 2) 2 V
  | 0, _ => 0
  | m+1, w => rankDecode b m (w >>> m) + wedgePair (b m) (unpackDirection b w m)

theorem rankDecode_xor (b : ℕ → V) (m u v : ℕ) :
    rankDecode b m (u ^^^ v)=rankDecode b m u+rankDecode b m v := by
  induction m generalizing u v with
  | zero => simp [rankDecode]
  | succ m ih =>
    simp only [rankDecode,Nat.shiftRight_xor_distrib,ih,unpackDirection_xor,wedgePair_add_right]
    abel

theorem rankDecode_zero (b : ℕ → V) (m : ℕ) : rankDecode b m 0=0 := by
  have h := rankDecode_xor b m 0 0
  rw [Nat.xor_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem rankDecode_word (b : ℕ → V) (m u v : ℕ) :
    rankDecode b m (rankWord u v m)=
      wedgePair (unpackDirection b u m) (unpackDirection b v m) := by
  induction m with
  | zero => simp [rankDecode,unpackDirection,wedgePair_diag]
  | succ m ih =>
    let a := binaryWedgeRow m u v
    let r := packedLow m a
    have hr : r < 2^m := by
      unfold r packedLow
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by positivity)
    have hword : rankWord u v (m+1)=2^m * rankWord u v m+r := by
      simp only [rankWord,r,packedLow,a,binaryWedgeRow]
    have ht : rankWord u v (m+1) >>> m=rankWord u v m := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [hword,Nat.testBit_shiftRight,Nat.testBit_two_pow_mul_add _ hr]
      simp
    have hl (i : ℕ) (hi : i < m) :
        (rankWord u v (m+1)).testBit i=a.testBit i := by
      rw [hword,Nat.testBit_two_pow_mul_add _ hr,if_pos hi]
      unfold r packedLow
      rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
      simp [hi]
    have hlow : ∀ j ≤ m, unpackDirection b (rankWord u v (m+1)) j=unpackDirection b a j := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j hj =>
        intro h
        simp only [unpackDirection,hj (by omega),hl j (by omega)]
    rw [rankDecode,ht,ih,hlow m le_rfl,unpackDirection_wedge_step]
    <;> rfl

theorem rankCheck_ext (b : ℕ → V) (m c : ℕ) (rs : List (ℕ × ℕ × ℕ))
    (hc : rankCheck m c rs=true) (hcover : ∀ z, ∃ w, unpackDirection b w m=z)
    (A B : V → V → K)
    (ha : ∀ a b, bit (A a b)) (hal : ∀ a b c, A (a+b) c=A a c+A b c)
    (har : ∀ a b c, A a (b+c)=A a b+A a c) (haa : ∀ a, A a a=0)
    (hb : ∀ a b, bit (B a b)) (hbl : ∀ a b c, B (a+b) c=B a c+B b c)
    (hbr : ∀ a b c, B a (b+c)=B a b+B a c) (hba : ∀ a, B a a=0)
    (he : ∀ r ∈ rs, A (unpackDirection b r.1 m) (unpackDirection b r.2.1 m)=
      B (unpackDirection b r.1 m) (unpackDirection b r.2.1 m)) : A=B := by
  let ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  obtain ⟨f,hf⟩ := readWedge_exists ι A ha hal har haa
  obtain ⟨g,hg⟩ := readWedge_exists ι B hb hbl hbr hba
  subst A
  subst B
  let P (w : ℕ) := ι (f (rankDecode b m w))=ι (g (rankDecode b m w))
  have hx (u v : ℕ) (hu : P u) (hv : P v) : P (u ^^^ v) := by
    unfold P at hu hv ⊢
    simp only [rankDecode_xor,map_add,hu,hv]
  have hz : P 0 := by simp [P,rankDecode_zero]
  simp only [rankCheck,Bool.and_eq_true] at hc
  have h := rankPivot_sound P hz hx _ _ hc.2 (by
    intro x h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    simp only [P,rankDecode_word]
    exact he r hr)
  funext x y
  obtain ⟨u,rfl⟩ := hcover x
  obtain ⟨v,rfl⟩ := hcover y
  have hd := h _ (rankWord_bound u v m)
  unfold P at hd
  rw [rankDecode_word] at hd
  exact hd

end RankDecoding

def rankBound [Fintype K] (n : ℕ) (k : K) (c : ℕ) : Prop :=
  ∃ f : saturatedPolars n k → (Fin c → Bool), Function.Injective f

set_option maxHeartbeats 1200000 in
theorem rankBound_of_samples [Fintype K] (n : ℕ) (hcard : Fintype.card K=2^n)
    (k : K) (rs : List (ℕ × ℕ × ℕ)) (hc : rankCheck (2*n-1) (2*n) rs=true)
    (hs : releaseSamples n k (rankObserved rs)) : rankBound n k (2*n) := by
  classical
  letI := observationModule n k
  obtain ⟨b,hb,he⟩ := hs
  let u := fun r : ℕ × ℕ × ℕ => unpackDirection b r.1 (2*n-1)
  let v := fun r : ℕ × ℕ × ℕ => unpackDirection b r.2.1 (2*n-1)
  have hs' (r) (hr : r ∈ rankObserved rs) : saturatedPair n k (u r) (v r) := by
    have hd := reference_affine_samples n k b _ hb (u r) (v r) (packedParity K r.2.2)
      (he r hr 0 (Or.inl rfl)) (fun i hi => he r hr (b i) (Or.inr ⟨i,hi,rfl⟩))
    by_cases hbit : r.2.2.testBit 0=true
    · apply Or.inr
      apply (signedCorrelation_neg_iff _ (referenceLift_bit n hcard k) _ _).mpr
      intro z
      rw [hd]
      simp [packedParity,hbit]
    · apply Or.inl
      apply (signedCorrelation_pos_iff _ _ _).mpr
      intro z
      rw [hd]
      simp [packedParity,hbit]
  have hlen : (rankComplement rs).length=2*n := by
    have h := hc
    simp only [rankCheck,Bool.and_eq_true,beq_iff_eq] at h
    exact h.1
  let read := fun (A : saturatedPolars n k) (i : Fin (rankComplement rs).length) =>
    decide (A.val (u ((rankComplement rs).get i)) (v ((rankComplement rs).get i))=1)
  suffices rankBound n k (rankComplement rs).length by rwa [hlen] at this
  refine ⟨read,?_⟩
  intro A B h
  obtain ⟨ha,hal,har,_,haa,hav⟩ := A.property
  obtain ⟨hd,hdl,hdr,_,hda,hdv⟩ := B.property
  apply Subtype.ext
  apply rankCheck_ext b _ _ rs hc hb A.val B.val ha hal har haa hd hdl hdr hda
  intro r hr
  change A.val (u r) (v r)=B.val (u r) (v r)
  by_cases h2 : r.2.2=2
  · have hmem : r ∈ rankComplement rs := List.mem_filter.mpr ⟨hr,beq_iff_eq.mpr h2⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
    have h' := congrFun h i
    unfold read at h'
    rw [hi] at h'
    rcases ha (u r) (v r) with h1|h1 <;> rcases hd (u r) (v r) with h3|h3 <;>
      simp [h1,h3] at h' ⊢
  · have hm : r ∈ rankObserved rs := List.mem_filter.mpr ⟨hr,by simp [h2]⟩
    rw [hav _ _ (hs' r hm),hdv _ _ (hs' r hm)]

theorem rankBound_scale [Fintype K] (n : ℕ) (k l s : K)
    (hs : s ≠ 0) (hl : l=s^3*k) (m : ℕ) (hc : rankBound n k m) :
    rankBound n l m := by
  let e := cubeScale n k l s hs hl
  have pull (A : saturatedPolars n l) :
      (fun u v => A.val (e u) (e v)) ∈ saturatedPolars n k := by
    obtain ⟨hb,hL,hR,hsym,ha,hv⟩ := A.property
    refine ⟨fun a b => hb _ _,?_,?_,fun a b => hsym _ _,fun a => ha _,?_⟩
    · intro u v w
      simp only [map_add,hL]
    · intro u v w
      simp only [map_add,hR]
    · intro u v huv
      apply hv
      unfold saturatedPair at huv ⊢
      rw [show signedCorrelation (referenceLift n l) (e u) (e v)=
          signedCorrelation (referenceLift n k) u v from cubeScale_correlation n k l s hs hl u v,
        ← Fintype.card_congr e.toEquiv]
      exact huv
  obtain ⟨f,hf⟩ := hc
  refine ⟨fun A => f ⟨_,pull A⟩,?_⟩
  intro A B h
  have he := congrArg Subtype.val (hf h)
  apply Subtype.ext
  funext u v
  obtain ⟨a,rfl⟩ := e.surjective u
  obtain ⟨b,rfl⟩ := e.surjective v
  exact congrFun (congrFun he a) b

theorem rankBound_polars [Fintype K] (n : ℕ) (hn : 7 ≤ n)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (hc : rankBound n k (2*n)) :
    saturatedPolars n k=Set.range (explicitPolar n k) := by
  classical
  obtain ⟨f,hf⟩ := hc
  let g : traceDual n k × Bool × K → saturatedPolars n k :=
    fun p => ⟨_,explicitPolar_mem n hn hcard k hk p⟩
  have hi : Function.Injective g := by
    intro a b h
    exact explicitPolar_injective n hn hcard k hk (congrArg Subtype.val h)
  have hj : Function.Bijective (f ∘ g) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨hf.comp hi,?_⟩
    rw [Fintype.card_prod,Fintype.card_prod,traceDual_card n (by omega) hcard k hk,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,hcard,← mul_assoc,← pow_succ,← pow_add]
    congr 1
    omega
  apply Set.ext
  intro A
  constructor
  · intro h
    obtain ⟨p,hp⟩ := hj.2 (f ⟨A,h⟩)
    exact ⟨p,congrArg Subtype.val (show g p=⟨A,h⟩ from hf hp)⟩
  · rintro ⟨p,rfl⟩
    exact explicitPolar_mem n hn hcard k hk p

theorem rankBound_three_reps [Fintype K] (n m d : ℕ) (hd : 0 < d)
    (hsize : Fintype.card K-1=3*d) (a b : K)
    (ha : a≠0) (hb : b≠0) (ha1 : a^d≠1) (hb1 : b^d≠1) (hab : a^d≠b^d)
    (c1 : rankBound n (1:K) m)
    (ca : rankBound n a m) (cb : rankBound n b m)
    (k : K) (hk : k≠0) : rankBound n k m := by
  have hc (u : K) (hu : u≠0) : (u^d)^3=1 := by
    rw [← pow_mul,mul_comm d,← hsize]
    exact FiniteField.pow_card_sub_one_eq_one u hu
  have move (u : K) (hu : u≠0) (he : k^d=u^d) (c : rankBound n u m) :
      rankBound n k m := by
    obtain ⟨s,hs,heq⟩ := equal_cube_character d hd hsize k u hk hu he
    exact rankBound_scale n u k s hs heq m c
  rcases cube_character_trichotomy _ _ _ (hc k hk) (hc a ha) (hc b hb) ha1 hb1 hab with h|h|h
  · exact move 1 one_ne_zero (h.trans (one_pow d).symm) c1
  · exact move a ha h ca
  · exact move b hb h cb

theorem rankBound_odd_cases [Fintype K] (n m : ℕ)
    (hn : n=7 ∨ n=9 ∨ n=11) (hcard : Fintype.card K=2^n)
    (c : rankBound n (1:K) m) (k : K) (hk : k≠0) :
    rankBound n k m := by
  have hex : ∃ t : ℕ, t*3=2*Fintype.card K-1 := by
    rw [hcard]
    rcases hn with rfl|rfl|rfl
    · exact ⟨85,by decide⟩
    · exact ⟨341,by decide⟩
    · exact ⟨1365,by decide⟩
  obtain ⟨t,ht⟩ := hex
  have hs : k=(k^t)^3*1 := by
    have hpos : 0 < Fintype.card K := Fintype.card_pos
    rw [mul_one,← pow_mul,ht,show 2*Fintype.card K-1=Fintype.card K+(Fintype.card K-1) by omega,
      pow_add,FiniteField.pow_card,FiniteField.pow_card_sub_one_eq_one k hk,mul_one]
  exact rankBound_scale n 1 k (k^t) (pow_ne_zero _ hk) hs m c

theorem rankBound_character_pair [Fintype K] (n m d : ℕ) (hd : 0 < d)
    (hsize : Fintype.card K-1=3*d) (a b : K)
    (hp : (a^d)^2+a^d+1=0 ∧ a^d+b^d=1)
    (c1 : rankBound n (1:K) m)
    (ca : rankBound n a m) (cb : rankBound n b m)
    (k : K) (hk : k≠0) : rankBound n k m := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  obtain ⟨hu,hv⟩ := hp
  have h0 : a^d≠0 := by
    intro h
    rw [h] at hu
    simp at hu
  have h1 : a^d≠1 := by
    intro h
    rw [h] at hu
    apply (one_ne_zero : (1:K)≠0)
    linear_combination hu - h2
  have hb0 : b^d≠0 := by
    intro h
    rw [h,add_zero] at hv
    exact h1 hv
  have hb1 : b^d≠1 := by
    intro h
    rw [h] at hv
    exact h0 (add_right_cancel (hv.trans (zero_add _).symm))
  have hab : a^d≠b^d := by
    intro h
    rw [← h] at hv
    apply (one_ne_zero : (1:K)≠0)
    linear_combination a^d*h2 - hv
  exact rankBound_three_reps n m d hd hsize a b
    (fun h => h0 (by rw [h,zero_pow hd.ne'])) (fun h => hb0 (by rw [h,zero_pow hd.ne']))
    h1 hb1 hab c1 ca cb k hk

theorem rankBound_release_8 [Fintype K] (m : ℕ)
    (hcard : Fintype.card K=2^8) (x : K) (hp : x^8+x^4+x^3+x+1=0)
    (c1 : rankBound 8 (1:K) m)
    (ca : rankBound 8 x m) (cb : rankBound 8 (x^2) m)
    (k : K) (hk : k≠0) : rankBound 8 k m :=
  rankBound_character_pair 8 m 85 (by decide)
    (by rw [hcard]; decide) x (x^2) (release_characters_8 x hp) c1 ca cb k hk

theorem rankBound_release_10 [Fintype K] (m : ℕ)
    (hcard : Fintype.card K=2^10) (x : K) (hp : x^10+x^3+1=0)
    (c1 : rankBound 10 (1:K) m)
    (ca : rankBound 10 x m) (cb : rankBound 10 (x+1) m)
    (k : K) (hk : k≠0) : rankBound 10 k m :=
  rankBound_character_pair 10 m 341 (by decide)
    (by rw [hcard]; decide) x (x+1) (release_characters_10 x hp) c1 ca cb k hk

theorem rankBound_release_12 [Fintype K] (m : ℕ)
    (hcard : Fintype.card K=2^12) (x : K) (hp : x^12+x^6+x^4+x+1=0)
    (c1 : rankBound 12 (1:K) m)
    (ca : rankBound 12 x m) (cb : rankBound 12 (x+1) m)
    (k : K) (hk : k≠0) : rankBound 12 k m :=
  rankBound_character_pair 12 m 1365 (by decide)
    (by rw [hcard]; decide) x (x+1) (release_characters_12 x hp) c1 ca cb k hk

set_option maxHeartbeats 1800000 in
theorem rankRoot_7 [Fintype K] (hcard : Fintype.card K=2^7)
    (x : K) (hp : x^7+x+1=0)
    (k : K) (hk : k≠0) : rankBound 7 k (2*7) := by
  have hpoly : packedScalar x (7+1) 131=0 := by
    change (0:K)+x^0+x^1+0+0+0+0+0+x^7=0
    linear_combination hp
  have hl1 : packedScalar x 7 1=(1:K) := by
    change (0:K)+x^0+0+0+0+0+0+0=(1:K)
    ring
  have h1 := packedFrameCheck_realize 7 (by decide) hcard (1:K) x 131 1 0
    (by decide) hpoly hl1 _ releaseFrameCheck_7_1
  have c0 : rankBound 7 (1:K) (2*7) :=
    rankBound_of_samples 7 hcard (1:K) rankRows_7_1 rankVerified_7_1
      (releaseFrame_samples 7 (1:K) x 131 1 0 (by decide) hpoly h1 _ rankSamples_7_1)
  exact rankBound_odd_cases 7 (2*7) (by decide) hcard c0 k hk

open Polynomial in
theorem rankFinite_7 [Fintype K] (hcard : Fintype.card K=2^7)
    (k : K) (hk : k≠0) : rankBound 7 k (2*7) := by
  have hd : degree (X^7+X+1 : (AlgebraicClosure K)[X]) ≠ 0 := by
    have hd0 : natDegree (X^7 : (AlgebraicClosure K)[X])=7 := by simp
    have hd1 : natDegree (X^7+X : (AlgebraicClosure K)[X])=7 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd0]
      rw [hd0]
      norm_num
    have hd2 : natDegree (X^7+X+1 : (AlgebraicClosure K)[X])=7 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd1]
      rw [hd1]
      norm_num
    intro hzero
    have he := hd2
    rw [eq_C_of_degree_le_zero hzero.le,natDegree_C] at he
    norm_num at he
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hd
  have he : a^7+a+1=0 := by simpa [IsRoot.def] using ha
  have hp : packedScalar a (7+1) 131=0 := by
    change (0:AlgebraicClosure K)+a^0+a^1+0+0+0+0+0+a^7=0
    linear_combination he
  obtain ⟨x,hx⟩ := packedRoot_descend 7 131 (by decide) hcard (by decide)
    (by decide +kernel) a hp
  refine rankRoot_7 hcard x ?_ k hk
  apply (algebraMap K (AlgebraicClosure K)).injective
  simpa only [_root_.map_add,_root_.map_pow,_root_.map_one,_root_.map_zero,hx] using he

set_option maxHeartbeats 1800000 in
theorem rankRoot_8 [Fintype K] (hcard : Fintype.card K=2^8)
    (x : K) (hp : x^8+x^4+x^3+x+1=0)
    (k : K) (hk : k≠0) : rankBound 8 k (2*8) := by
  have hpoly : packedScalar x (8+1) 283=0 := by
    change (0:K)+x^0+x^1+0+x^3+x^4+0+0+0+x^8=0
    linear_combination hp
  have hl1 : packedScalar x 8 1=(1:K) := by
    change (0:K)+x^0+0+0+0+0+0+0+0=(1:K)
    ring
  have h1 := packedFrameCheck_realize 8 (by decide) hcard (1:K) x 283 1 0
    (by decide) hpoly hl1 _ releaseFrameCheck_8_1
  have hl2 : packedScalar x 8 2=x := by
    change (0:K)+0+x^1+0+0+0+0+0+0=x
    ring
  have ha := packedFrameCheck_realize 8 (by decide) hcard x x 283 2 1
    (by decide) hpoly hl2 _ releaseFrameCheck_8_2
  have hl4 : packedScalar x 8 4=(x^2) := by
    change (0:K)+0+0+x^2+0+0+0+0+0=(x^2)
    ring
  have hb := packedFrameCheck_realize 8 (by decide) hcard (x^2) x 283 4 2
    (by decide) hpoly hl4 _ releaseFrameCheck_8_4
  have c0 : rankBound 8 (1:K) (2*8) :=
    rankBound_of_samples 8 hcard (1:K) rankRows_8_1 rankVerified_8_1
      (releaseFrame_samples 8 (1:K) x 283 1 0 (by decide) hpoly h1 _ rankSamples_8_1)
  have c1 : rankBound 8 x (2*8) :=
    rankBound_of_samples 8 hcard x rankRows_8_2 rankVerified_8_2
      (releaseFrame_samples 8 x x 283 2 1 (by decide) hpoly ha _ rankSamples_8_2)
  have c2 : rankBound 8 (x^2) (2*8) :=
    rankBound_of_samples 8 hcard (x^2) rankRows_8_4 rankVerified_8_4
      (releaseFrame_samples 8 (x^2) x 283 4 2 (by decide) hpoly hb _ rankSamples_8_4)
  exact rankBound_release_8 (2*8) hcard x hp c0 c1 c2 k hk

open Polynomial in
theorem rankFinite_8 [Fintype K] (hcard : Fintype.card K=2^8)
    (k : K) (hk : k≠0) : rankBound 8 k (2*8) := by
  have hd : degree (X^8+X^4+X^3+X+1 : (AlgebraicClosure K)[X]) ≠ 0 := by
    have hd0 : natDegree (X^8 : (AlgebraicClosure K)[X])=8 := by simp
    have hd1 : natDegree (X^8+X^4 : (AlgebraicClosure K)[X])=8 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd0]
      rw [hd0]
      norm_num
    have hd2 : natDegree (X^8+X^4+X^3 : (AlgebraicClosure K)[X])=8 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd1]
      rw [hd1]
      norm_num
    have hd3 : natDegree (X^8+X^4+X^3+X : (AlgebraicClosure K)[X])=8 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd2]
      rw [hd2]
      norm_num
    have hd4 : natDegree (X^8+X^4+X^3+X+1 : (AlgebraicClosure K)[X])=8 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd3]
      rw [hd3]
      norm_num
    intro hzero
    have he := hd4
    rw [eq_C_of_degree_le_zero hzero.le,natDegree_C] at he
    norm_num at he
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hd
  have he : a^8+a^4+a^3+a+1=0 := by simpa [IsRoot.def] using ha
  have hp : packedScalar a (8+1) 283=0 := by
    change (0:AlgebraicClosure K)+a^0+a^1+0+a^3+a^4+0+0+0+a^8=0
    linear_combination he
  obtain ⟨x,hx⟩ := packedRoot_descend 8 283 (by decide) hcard (by decide)
    (by decide +kernel) a hp
  refine rankRoot_8 hcard x ?_ k hk
  apply (algebraMap K (AlgebraicClosure K)).injective
  simpa only [_root_.map_add,_root_.map_pow,_root_.map_one,_root_.map_zero,hx] using he

set_option maxHeartbeats 1800000 in
theorem rankRoot_9 [Fintype K] (hcard : Fintype.card K=2^9)
    (x : K) (hp : x^9+x^4+1=0)
    (k : K) (hk : k≠0) : rankBound 9 k (2*9) := by
  have hpoly : packedScalar x (9+1) 529=0 := by
    change (0:K)+x^0+0+0+0+x^4+0+0+0+0+x^9=0
    linear_combination hp
  have hl1 : packedScalar x 9 1=(1:K) := by
    change (0:K)+x^0+0+0+0+0+0+0+0+0=(1:K)
    ring
  have h1 := packedFrameCheck_realize 9 (by decide) hcard (1:K) x 529 1 0
    (by decide) hpoly hl1 _ releaseFrameCheck_9_1
  have c0 : rankBound 9 (1:K) (2*9) :=
    rankBound_of_samples 9 hcard (1:K) rankRows_9_1 rankVerified_9_1
      (releaseFrame_samples 9 (1:K) x 529 1 0 (by decide) hpoly h1 _ rankSamples_9_1)
  exact rankBound_odd_cases 9 (2*9) (by decide) hcard c0 k hk

open Polynomial in
theorem rankFinite_9 [Fintype K] (hcard : Fintype.card K=2^9)
    (k : K) (hk : k≠0) : rankBound 9 k (2*9) := by
  have hd : degree (X^9+X^4+1 : (AlgebraicClosure K)[X]) ≠ 0 := by
    have hd0 : natDegree (X^9 : (AlgebraicClosure K)[X])=9 := by simp
    have hd1 : natDegree (X^9+X^4 : (AlgebraicClosure K)[X])=9 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd0]
      rw [hd0]
      norm_num
    have hd2 : natDegree (X^9+X^4+1 : (AlgebraicClosure K)[X])=9 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd1]
      rw [hd1]
      norm_num
    intro hzero
    have he := hd2
    rw [eq_C_of_degree_le_zero hzero.le,natDegree_C] at he
    norm_num at he
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hd
  have he : a^9+a^4+1=0 := by simpa [IsRoot.def] using ha
  have hp : packedScalar a (9+1) 529=0 := by
    change (0:AlgebraicClosure K)+a^0+0+0+0+a^4+0+0+0+0+a^9=0
    linear_combination he
  obtain ⟨x,hx⟩ := packedRoot_descend 9 529 (by decide) hcard (by decide)
    (by decide +kernel) a hp
  refine rankRoot_9 hcard x ?_ k hk
  apply (algebraMap K (AlgebraicClosure K)).injective
  simpa only [_root_.map_add,_root_.map_pow,_root_.map_one,_root_.map_zero,hx] using he

set_option maxHeartbeats 1800000 in
theorem rankRoot_10 [Fintype K] (hcard : Fintype.card K=2^10)
    (x : K) (hp : x^10+x^3+1=0)
    (k : K) (hk : k≠0) : rankBound 10 k (2*10) := by
  have hpoly : packedScalar x (10+1) 1033=0 := by
    change (0:K)+x^0+0+0+x^3+0+0+0+0+0+0+x^10=0
    linear_combination hp
  have hl1 : packedScalar x 10 1=(1:K) := by
    change (0:K)+x^0+0+0+0+0+0+0+0+0+0=(1:K)
    ring
  have h1 := packedFrameCheck_realize 10 (by decide) hcard (1:K) x 1033 1 0
    (by decide) hpoly hl1 _ releaseFrameCheck_10_1
  have hl2 : packedScalar x 10 2=x := by
    change (0:K)+0+x^1+0+0+0+0+0+0+0+0=x
    ring
  have ha := packedFrameCheck_realize 10 (by decide) hcard x x 1033 2 1
    (by decide) hpoly hl2 _ releaseFrameCheck_10_2
  have hl3 : packedScalar x 10 3=(x+1) := by
    change (0:K)+x^0+x^1+0+0+0+0+0+0+0+0=(x+1)
    ring
  have hb := packedFrameCheck_realize 10 (by decide) hcard (x+1) x 1033 3 0
    (by decide) hpoly hl3 _ releaseFrameCheck_10_3
  have c0 : rankBound 10 (1:K) (2*10) :=
    rankBound_of_samples 10 hcard (1:K) rankRows_10_1 rankVerified_10_1
      (releaseFrame_samples 10 (1:K) x 1033 1 0 (by decide) hpoly h1 _ rankSamples_10_1)
  have c1 : rankBound 10 x (2*10) :=
    rankBound_of_samples 10 hcard x rankRows_10_2 rankVerified_10_2
      (releaseFrame_samples 10 x x 1033 2 1 (by decide) hpoly ha _ rankSamples_10_2)
  have c2 : rankBound 10 (x+1) (2*10) :=
    rankBound_of_samples 10 hcard (x+1) rankRows_10_3 rankVerified_10_3
      (releaseFrame_samples 10 (x+1) x 1033 3 0 (by decide) hpoly hb _ rankSamples_10_3)
  exact rankBound_release_10 (2*10) hcard x hp c0 c1 c2 k hk

open Polynomial in
theorem rankFinite_10 [Fintype K] (hcard : Fintype.card K=2^10)
    (k : K) (hk : k≠0) : rankBound 10 k (2*10) := by
  have hd : degree (X^10+X^3+1 : (AlgebraicClosure K)[X]) ≠ 0 := by
    have hd0 : natDegree (X^10 : (AlgebraicClosure K)[X])=10 := by simp
    have hd1 : natDegree (X^10+X^3 : (AlgebraicClosure K)[X])=10 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd0]
      rw [hd0]
      norm_num
    have hd2 : natDegree (X^10+X^3+1 : (AlgebraicClosure K)[X])=10 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd1]
      rw [hd1]
      norm_num
    intro hzero
    have he := hd2
    rw [eq_C_of_degree_le_zero hzero.le,natDegree_C] at he
    norm_num at he
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hd
  have he : a^10+a^3+1=0 := by simpa [IsRoot.def] using ha
  have hp : packedScalar a (10+1) 1033=0 := by
    change (0:AlgebraicClosure K)+a^0+0+0+a^3+0+0+0+0+0+0+a^10=0
    linear_combination he
  obtain ⟨x,hx⟩ := packedRoot_descend 10 1033 (by decide) hcard (by decide)
    (by decide +kernel) a hp
  refine rankRoot_10 hcard x ?_ k hk
  apply (algebraMap K (AlgebraicClosure K)).injective
  simpa only [_root_.map_add,_root_.map_pow,_root_.map_one,_root_.map_zero,hx] using he

set_option maxHeartbeats 1800000 in
theorem rankRoot_11 [Fintype K] (hcard : Fintype.card K=2^11)
    (x : K) (hp : x^11+x^2+1=0)
    (k : K) (hk : k≠0) : rankBound 11 k (2*11) := by
  have hpoly : packedScalar x (11+1) 2053=0 := by
    change (0:K)+x^0+0+x^2+0+0+0+0+0+0+0+0+x^11=0
    linear_combination hp
  have hl1 : packedScalar x 11 1=(1:K) := by
    change (0:K)+x^0+0+0+0+0+0+0+0+0+0+0=(1:K)
    ring
  have h1 := packedFrameCheck_realize 11 (by decide) hcard (1:K) x 2053 1 0
    (by decide) hpoly hl1 _ releaseFrameCheck_11_1
  have c0 : rankBound 11 (1:K) (2*11) :=
    rankBound_of_samples 11 hcard (1:K) rankRows_11_1 rankVerified_11_1
      (releaseFrame_samples 11 (1:K) x 2053 1 0 (by decide) hpoly h1 _ rankSamples_11_1)
  exact rankBound_odd_cases 11 (2*11) (by decide) hcard c0 k hk

open Polynomial in
theorem rankFinite_11 [Fintype K] (hcard : Fintype.card K=2^11)
    (k : K) (hk : k≠0) : rankBound 11 k (2*11) := by
  have hd : degree (X^11+X^2+1 : (AlgebraicClosure K)[X]) ≠ 0 := by
    have hd0 : natDegree (X^11 : (AlgebraicClosure K)[X])=11 := by simp
    have hd1 : natDegree (X^11+X^2 : (AlgebraicClosure K)[X])=11 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd0]
      rw [hd0]
      norm_num
    have hd2 : natDegree (X^11+X^2+1 : (AlgebraicClosure K)[X])=11 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd1]
      rw [hd1]
      norm_num
    intro hzero
    have he := hd2
    rw [eq_C_of_degree_le_zero hzero.le,natDegree_C] at he
    norm_num at he
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hd
  have he : a^11+a^2+1=0 := by simpa [IsRoot.def] using ha
  have hp : packedScalar a (11+1) 2053=0 := by
    change (0:AlgebraicClosure K)+a^0+0+a^2+0+0+0+0+0+0+0+0+a^11=0
    linear_combination he
  obtain ⟨x,hx⟩ := packedRoot_descend 11 2053 (by decide) hcard (by decide)
    (by decide +kernel) a hp
  refine rankRoot_11 hcard x ?_ k hk
  apply (algebraMap K (AlgebraicClosure K)).injective
  simpa only [_root_.map_add,_root_.map_pow,_root_.map_one,_root_.map_zero,hx] using he

set_option maxHeartbeats 1800000 in
theorem rankRoot_12 [Fintype K] (hcard : Fintype.card K=2^12)
    (x : K) (hp : x^12+x^6+x^4+x+1=0)
    (k : K) (hk : k≠0) : rankBound 12 k (2*12) := by
  have hpoly : packedScalar x (12+1) 4179=0 := by
    change (0:K)+x^0+x^1+0+0+x^4+0+x^6+0+0+0+0+0+x^12=0
    linear_combination hp
  have hl1 : packedScalar x 12 1=(1:K) := by
    change (0:K)+x^0+0+0+0+0+0+0+0+0+0+0+0=(1:K)
    ring
  have h1 := packedFrameCheck_realize 12 (by decide) hcard (1:K) x 4179 1 0
    (by decide) hpoly hl1 _ releaseFrameCheck_12_1
  have hl2 : packedScalar x 12 2=x := by
    change (0:K)+0+x^1+0+0+0+0+0+0+0+0+0+0=x
    ring
  have ha := packedFrameCheck_realize 12 (by decide) hcard x x 4179 2 1
    (by decide) hpoly hl2 _ releaseFrameCheck_12_2
  have hl3 : packedScalar x 12 3=(x+1) := by
    change (0:K)+x^0+x^1+0+0+0+0+0+0+0+0+0+0=(x+1)
    ring
  have hb := packedFrameCheck_realize 12 (by decide) hcard (x+1) x 4179 3 0
    (by decide) hpoly hl3 _ releaseFrameCheck_12_3
  have c0 : rankBound 12 (1:K) (2*12) :=
    rankBound_of_samples 12 hcard (1:K) rankRows_12_1 rankVerified_12_1
      (releaseFrame_samples 12 (1:K) x 4179 1 0 (by decide) hpoly h1 _ rankSamples_12_1)
  have c1 : rankBound 12 x (2*12) :=
    rankBound_of_samples 12 hcard x rankRows_12_2 rankVerified_12_2
      (releaseFrame_samples 12 x x 4179 2 1 (by decide) hpoly ha _ rankSamples_12_2)
  have c2 : rankBound 12 (x+1) (2*12) :=
    rankBound_of_samples 12 hcard (x+1) rankRows_12_3 rankVerified_12_3
      (releaseFrame_samples 12 (x+1) x 4179 3 0 (by decide) hpoly hb _ rankSamples_12_3)
  exact rankBound_release_12 (2*12) hcard x hp c0 c1 c2 k hk

open Polynomial in
theorem rankFinite_12 [Fintype K] (hcard : Fintype.card K=2^12)
    (k : K) (hk : k≠0) : rankBound 12 k (2*12) := by
  have hd : degree (X^12+X^6+X^4+X+1 : (AlgebraicClosure K)[X]) ≠ 0 := by
    have hd0 : natDegree (X^12 : (AlgebraicClosure K)[X])=12 := by simp
    have hd1 : natDegree (X^12+X^6 : (AlgebraicClosure K)[X])=12 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd0]
      rw [hd0]
      norm_num
    have hd2 : natDegree (X^12+X^6+X^4 : (AlgebraicClosure K)[X])=12 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd1]
      rw [hd1]
      norm_num
    have hd3 : natDegree (X^12+X^6+X^4+X : (AlgebraicClosure K)[X])=12 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd2]
      rw [hd2]
      norm_num
    have hd4 : natDegree (X^12+X^6+X^4+X+1 : (AlgebraicClosure K)[X])=12 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd3]
      rw [hd3]
      norm_num
    intro hzero
    have he := hd4
    rw [eq_C_of_degree_le_zero hzero.le,natDegree_C] at he
    norm_num at he
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hd
  have he : a^12+a^6+a^4+a+1=0 := by simpa [IsRoot.def] using ha
  have hp : packedScalar a (12+1) 4179=0 := by
    change (0:AlgebraicClosure K)+a^0+a^1+0+0+a^4+0+a^6+0+0+0+0+0+a^12=0
    linear_combination he
  obtain ⟨x,hx⟩ := packedRoot_descend 12 4179 (by decide) hcard (by decide)
    (by decide +kernel) a hp
  refine rankRoot_12 hcard x ?_ k hk
  apply (algebraMap K (AlgebraicClosure K)).injective
  simpa only [_root_.map_add,_root_.map_pow,_root_.map_one,_root_.map_zero,hx] using he

theorem finitePolars [Fintype K] (n : ℕ) (hn : 7 ≤ n) (hn' : n ≤ 12)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    saturatedPolars n k=Set.range (explicitPolar n k) := by
  apply rankBound_polars n hn hcard k hk
  interval_cases n
  · exact rankFinite_7 hcard k hk
  · exact rankFinite_8 hcard k hk
  · exact rankFinite_9 hcard k hk
  · exact rankFinite_10 hcard k hk
  · exact rankFinite_11 hcard k hk
  · exact rankFinite_12 hcard k hk

theorem releaseSamples_certificate_7 [Fintype K] (hcard : Fintype.card K=2^7)
    (h1 : releaseSamples 7 (1:K) releaseRows_7_1)
    (k : K) (hk : k≠0) : saturatedCertificate 7 k 65 := by
  have c1 := saturatedCertificate_of_samples_fromPolars 7 (by decide) hcard (1:K) one_ne_zero
    (finitePolars 7 (by decide) (by decide) hcard (1:K) one_ne_zero)
    releaseRows_7_1 releaseRelation_7_1 h1
  exact saturatedCertificate_odd_cases 7 65 (by decide) hcard c1 k hk

theorem releaseSamples_certificate_8 [Fintype K] (hcard : Fintype.card K=2^8)
    (x : K) (hp : x^8+x^4+x^3+x+1=0)
    (h1 : releaseSamples 8 (1:K) releaseRows_8_1)
    (ha : releaseSamples 8 x releaseRows_8_2)
    (hb : releaseSamples 8 (x^2) releaseRows_8_4)
    (k : K) (hk : k≠0) : saturatedCertificate 8 k 90 := by
  have c1 := saturatedCertificate_of_samples_fromPolars 8 (by decide) hcard (1:K) one_ne_zero
    (finitePolars 8 (by decide) (by decide) hcard (1:K) one_ne_zero)
    releaseRows_8_1 releaseRelation_8_1 h1
  have hx : x≠0 := by
    intro hz
    rw [hz] at hp
    simp at hp
  have hy : x^2≠0 := pow_ne_zero 2 hx
  have ca := saturatedCertificate_of_samples_fromPolars 8 (by decide) hcard x hx
    (finitePolars 8 (by decide) (by decide) hcard x hx)
    releaseRows_8_2 releaseRelation_8_2 ha
  have cb := saturatedCertificate_of_samples_fromPolars 8 (by decide) hcard (x^2) hy
    (finitePolars 8 (by decide) (by decide) hcard (x^2) hy)
    releaseRows_8_4 releaseRelation_8_4 hb
  exact saturatedCertificate_release_8 90 hcard x hp c1 ca cb k hk

theorem releaseSamples_certificate_9 [Fintype K] (hcard : Fintype.card K=2^9)
    (h1 : releaseSamples 9 (1:K) releaseRows_9_1)
    (k : K) (hk : k≠0) : saturatedCertificate 9 k 119 := by
  have c1 := saturatedCertificate_of_samples_fromPolars 9 (by decide) hcard (1:K) one_ne_zero
    (finitePolars 9 (by decide) (by decide) hcard (1:K) one_ne_zero)
    releaseRows_9_1 releaseRelation_9_1 h1
  exact saturatedCertificate_odd_cases 9 119 (by decide) hcard c1 k hk

theorem releaseSamples_certificate_10 [Fintype K] (hcard : Fintype.card K=2^10)
    (x : K) (hp : x^10+x^3+1=0)
    (h1 : releaseSamples 10 (1:K) releaseRows_10_1)
    (ha : releaseSamples 10 x releaseRows_10_2)
    (hb : releaseSamples 10 (x+1) releaseRows_10_3)
    (k : K) (hk : k≠0) : saturatedCertificate 10 k 152 := by
  have c1 := saturatedCertificate_of_samples_fromPolars 10 (by decide) hcard (1:K) one_ne_zero
    (finitePolars 10 (by decide) (by decide) hcard (1:K) one_ne_zero)
    releaseRows_10_1 releaseRelation_10_1 h1
  have hx : x≠0 := by
    intro hz
    rw [hz] at hp
    simp at hp
  have hy : x+1≠0 := by
    intro hz
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    have he : x=1 := by linear_combination hz-h2
    rw [he] at hp
    simp only [one_pow] at hp
    apply (one_ne_zero : (1:K)≠0)
    linear_combination hp-h2
  have ca := saturatedCertificate_of_samples_fromPolars 10 (by decide) hcard x hx
    (finitePolars 10 (by decide) (by decide) hcard x hx)
    releaseRows_10_2 releaseRelation_10_2 ha
  have cb := saturatedCertificate_of_samples_fromPolars 10 (by decide) hcard (x+1) hy
    (finitePolars 10 (by decide) (by decide) hcard (x+1) hy)
    releaseRows_10_3 releaseRelation_10_3 hb
  exact saturatedCertificate_release_10 152 hcard x hp c1 ca cb k hk

theorem releaseSamples_certificate_11 [Fintype K] (hcard : Fintype.card K=2^11)
    (h1 : releaseSamples 11 (1:K) releaseRows_11_1)
    (k : K) (hk : k≠0) : saturatedCertificate 11 k 189 := by
  have c1 := saturatedCertificate_of_samples_fromPolars 11 (by decide) hcard (1:K) one_ne_zero
    (finitePolars 11 (by decide) (by decide) hcard (1:K) one_ne_zero)
    releaseRows_11_1 releaseRelation_11_1 h1
  exact saturatedCertificate_odd_cases 11 189 (by decide) hcard c1 k hk

theorem releaseSamples_certificate_12 [Fintype K] (hcard : Fintype.card K=2^12)
    (x : K) (hp : x^12+x^6+x^4+x+1=0)
    (h1 : releaseSamples 12 (1:K) releaseRows_12_1)
    (ha : releaseSamples 12 x releaseRows_12_2)
    (hb : releaseSamples 12 (x+1) releaseRows_12_3)
    (k : K) (hk : k≠0) : saturatedCertificate 12 k 230 := by
  have c1 := saturatedCertificate_of_samples_fromPolars 12 (by decide) hcard (1:K) one_ne_zero
    (finitePolars 12 (by decide) (by decide) hcard (1:K) one_ne_zero)
    releaseRows_12_1 releaseRelation_12_1 h1
  have hx : x≠0 := by
    intro hz
    rw [hz] at hp
    simp at hp
  have hy : x+1≠0 := by
    intro hz
    have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
    have he : x=1 := by linear_combination hz-h2
    rw [he] at hp
    simp only [one_pow] at hp
    apply (one_ne_zero : (1:K)≠0)
    linear_combination hp-2*h2
  have ca := saturatedCertificate_of_samples_fromPolars 12 (by decide) hcard x hx
    (finitePolars 12 (by decide) (by decide) hcard x hx)
    releaseRows_12_2 releaseRelation_12_2 ha
  have cb := saturatedCertificate_of_samples_fromPolars 12 (by decide) hcard (x+1) hy
    (finitePolars 12 (by decide) (by decide) hcard (x+1) hy)
    releaseRows_12_3 releaseRelation_12_3 hb
  exact saturatedCertificate_release_12 230 hcard x hp c1 ca cb k hk

theorem releaseFrame_certificate_7 [Fintype K] (hcard : Fintype.card K=2^7)
    (x : K) (hp : x^7+x+1=0)
    (h1 : releaseFrame 7 (1:K) x 1 0)
    (k : K) (hk : k≠0) : saturatedCertificate 7 k 65 := by
  have hpoly : packedScalar x (7+1) 131=0 := by
    change (0:K)+x^0+x^1+0+0+0+0+0+x^7=0
    linear_combination hp
  exact releaseSamples_certificate_7 hcard
    (releaseFrame_samples 7 (1:K) x 131 1 0 (by decide) hpoly h1 _ releaseSampleCheck_7_1)
    k hk

theorem releaseFrame_certificate_8 [Fintype K] (hcard : Fintype.card K=2^8)
    (x : K) (hp : x^8+x^4+x^3+x+1=0)
    (h1 : releaseFrame 8 (1:K) x 1 0)
    (ha : releaseFrame 8 x x 2 1)
    (hb : releaseFrame 8 (x^2) x 4 2)
    (k : K) (hk : k≠0) : saturatedCertificate 8 k 90 := by
  have hpoly : packedScalar x (8+1) 283=0 := by
    change (0:K)+x^0+x^1+0+x^3+x^4+0+0+0+x^8=0
    linear_combination hp
  exact releaseSamples_certificate_8 hcard x hp
    (releaseFrame_samples 8 (1:K) x 283 1 0 (by decide) hpoly h1 _ releaseSampleCheck_8_1)
    (releaseFrame_samples 8 x x 283 2 1 (by decide) hpoly ha _ releaseSampleCheck_8_2)
    (releaseFrame_samples 8 (x^2) x 283 4 2 (by decide) hpoly hb _ releaseSampleCheck_8_4)
    k hk

theorem releaseFrame_certificate_9 [Fintype K] (hcard : Fintype.card K=2^9)
    (x : K) (hp : x^9+x^4+1=0)
    (h1 : releaseFrame 9 (1:K) x 1 0)
    (k : K) (hk : k≠0) : saturatedCertificate 9 k 119 := by
  have hpoly : packedScalar x (9+1) 529=0 := by
    change (0:K)+x^0+0+0+0+x^4+0+0+0+0+x^9=0
    linear_combination hp
  exact releaseSamples_certificate_9 hcard
    (releaseFrame_samples 9 (1:K) x 529 1 0 (by decide) hpoly h1 _ releaseSampleCheck_9_1)
    k hk

theorem releaseFrame_certificate_10 [Fintype K] (hcard : Fintype.card K=2^10)
    (x : K) (hp : x^10+x^3+1=0)
    (h1 : releaseFrame 10 (1:K) x 1 0)
    (ha : releaseFrame 10 x x 2 1)
    (hb : releaseFrame 10 (x+1) x 3 0)
    (k : K) (hk : k≠0) : saturatedCertificate 10 k 152 := by
  have hpoly : packedScalar x (10+1) 1033=0 := by
    change (0:K)+x^0+0+0+x^3+0+0+0+0+0+0+x^10=0
    linear_combination hp
  exact releaseSamples_certificate_10 hcard x hp
    (releaseFrame_samples 10 (1:K) x 1033 1 0 (by decide) hpoly h1 _ releaseSampleCheck_10_1)
    (releaseFrame_samples 10 x x 1033 2 1 (by decide) hpoly ha _ releaseSampleCheck_10_2)
    (releaseFrame_samples 10 (x+1) x 1033 3 0 (by decide) hpoly hb _ releaseSampleCheck_10_3)
    k hk

theorem releaseFrame_certificate_11 [Fintype K] (hcard : Fintype.card K=2^11)
    (x : K) (hp : x^11+x^2+1=0)
    (h1 : releaseFrame 11 (1:K) x 1 0)
    (k : K) (hk : k≠0) : saturatedCertificate 11 k 189 := by
  have hpoly : packedScalar x (11+1) 2053=0 := by
    change (0:K)+x^0+0+x^2+0+0+0+0+0+0+0+0+x^11=0
    linear_combination hp
  exact releaseSamples_certificate_11 hcard
    (releaseFrame_samples 11 (1:K) x 2053 1 0 (by decide) hpoly h1 _ releaseSampleCheck_11_1)
    k hk

theorem releaseFrame_certificate_12 [Fintype K] (hcard : Fintype.card K=2^12)
    (x : K) (hp : x^12+x^6+x^4+x+1=0)
    (h1 : releaseFrame 12 (1:K) x 1 0)
    (ha : releaseFrame 12 x x 2 1)
    (hb : releaseFrame 12 (x+1) x 3 0)
    (k : K) (hk : k≠0) : saturatedCertificate 12 k 230 := by
  have hpoly : packedScalar x (12+1) 4179=0 := by
    change (0:K)+x^0+x^1+0+0+x^4+0+x^6+0+0+0+0+0+x^12=0
    linear_combination hp
  exact releaseSamples_certificate_12 hcard x hp
    (releaseFrame_samples 12 (1:K) x 4179 1 0 (by decide) hpoly h1 _ releaseSampleCheck_12_1)
    (releaseFrame_samples 12 x x 4179 2 1 (by decide) hpoly ha _ releaseSampleCheck_12_2)
    (releaseFrame_samples 12 (x+1) x 4179 3 0 (by decide) hpoly hb _ releaseSampleCheck_12_3)
    k hk

theorem releaseRoot_certificate_7 [Fintype K] (hcard : Fintype.card K=2^7)
    (x : K) (hp : x^7+x+1=0)
    (k : K) (hk : k≠0) : saturatedCertificate 7 k 65 := by
  have hpoly : packedScalar x (7+1) 131=0 := by
    change (0:K)+x^0+x^1+0+0+0+0+0+x^7=0
    linear_combination hp
  have hl1 : packedScalar x 7 1=(1:K) := by
    change (0:K)+x^0+0+0+0+0+0+0=(1:K)
    ring
  have h1 := packedFrameCheck_realize 7 (by decide) hcard (1:K) x 131 1 0
    (by decide) hpoly hl1 _ releaseFrameCheck_7_1
  exact releaseFrame_certificate_7 hcard x hp h1 k hk

theorem releaseRoot_certificate_8 [Fintype K] (hcard : Fintype.card K=2^8)
    (x : K) (hp : x^8+x^4+x^3+x+1=0)
    (k : K) (hk : k≠0) : saturatedCertificate 8 k 90 := by
  have hpoly : packedScalar x (8+1) 283=0 := by
    change (0:K)+x^0+x^1+0+x^3+x^4+0+0+0+x^8=0
    linear_combination hp
  have hl1 : packedScalar x 8 1=(1:K) := by
    change (0:K)+x^0+0+0+0+0+0+0+0=(1:K)
    ring
  have h1 := packedFrameCheck_realize 8 (by decide) hcard (1:K) x 283 1 0
    (by decide) hpoly hl1 _ releaseFrameCheck_8_1
  have hl2 : packedScalar x 8 2=x := by
    change (0:K)+0+x^1+0+0+0+0+0+0=x
    ring
  have ha := packedFrameCheck_realize 8 (by decide) hcard x x 283 2 1
    (by decide) hpoly hl2 _ releaseFrameCheck_8_2
  have hl4 : packedScalar x 8 4=(x^2) := by
    change (0:K)+0+0+x^2+0+0+0+0+0=(x^2)
    ring
  have hb := packedFrameCheck_realize 8 (by decide) hcard (x^2) x 283 4 2
    (by decide) hpoly hl4 _ releaseFrameCheck_8_4
  exact releaseFrame_certificate_8 hcard x hp h1 ha hb k hk

theorem releaseRoot_certificate_9 [Fintype K] (hcard : Fintype.card K=2^9)
    (x : K) (hp : x^9+x^4+1=0)
    (k : K) (hk : k≠0) : saturatedCertificate 9 k 119 := by
  have hpoly : packedScalar x (9+1) 529=0 := by
    change (0:K)+x^0+0+0+0+x^4+0+0+0+0+x^9=0
    linear_combination hp
  have hl1 : packedScalar x 9 1=(1:K) := by
    change (0:K)+x^0+0+0+0+0+0+0+0+0=(1:K)
    ring
  have h1 := packedFrameCheck_realize 9 (by decide) hcard (1:K) x 529 1 0
    (by decide) hpoly hl1 _ releaseFrameCheck_9_1
  exact releaseFrame_certificate_9 hcard x hp h1 k hk

theorem releaseRoot_certificate_10 [Fintype K] (hcard : Fintype.card K=2^10)
    (x : K) (hp : x^10+x^3+1=0)
    (k : K) (hk : k≠0) : saturatedCertificate 10 k 152 := by
  have hpoly : packedScalar x (10+1) 1033=0 := by
    change (0:K)+x^0+0+0+x^3+0+0+0+0+0+0+x^10=0
    linear_combination hp
  have hl1 : packedScalar x 10 1=(1:K) := by
    change (0:K)+x^0+0+0+0+0+0+0+0+0+0=(1:K)
    ring
  have h1 := packedFrameCheck_realize 10 (by decide) hcard (1:K) x 1033 1 0
    (by decide) hpoly hl1 _ releaseFrameCheck_10_1
  have hl2 : packedScalar x 10 2=x := by
    change (0:K)+0+x^1+0+0+0+0+0+0+0+0=x
    ring
  have ha := packedFrameCheck_realize 10 (by decide) hcard x x 1033 2 1
    (by decide) hpoly hl2 _ releaseFrameCheck_10_2
  have hl3 : packedScalar x 10 3=(x+1) := by
    change (0:K)+x^0+x^1+0+0+0+0+0+0+0+0=(x+1)
    ring
  have hb := packedFrameCheck_realize 10 (by decide) hcard (x+1) x 1033 3 0
    (by decide) hpoly hl3 _ releaseFrameCheck_10_3
  exact releaseFrame_certificate_10 hcard x hp h1 ha hb k hk

theorem releaseRoot_certificate_11 [Fintype K] (hcard : Fintype.card K=2^11)
    (x : K) (hp : x^11+x^2+1=0)
    (k : K) (hk : k≠0) : saturatedCertificate 11 k 189 := by
  have hpoly : packedScalar x (11+1) 2053=0 := by
    change (0:K)+x^0+0+x^2+0+0+0+0+0+0+0+0+x^11=0
    linear_combination hp
  have hl1 : packedScalar x 11 1=(1:K) := by
    change (0:K)+x^0+0+0+0+0+0+0+0+0+0+0=(1:K)
    ring
  have h1 := packedFrameCheck_realize 11 (by decide) hcard (1:K) x 2053 1 0
    (by decide) hpoly hl1 _ releaseFrameCheck_11_1
  exact releaseFrame_certificate_11 hcard x hp h1 k hk

theorem releaseRoot_certificate_12 [Fintype K] (hcard : Fintype.card K=2^12)
    (x : K) (hp : x^12+x^6+x^4+x+1=0)
    (k : K) (hk : k≠0) : saturatedCertificate 12 k 230 := by
  have hpoly : packedScalar x (12+1) 4179=0 := by
    change (0:K)+x^0+x^1+0+0+x^4+0+x^6+0+0+0+0+0+x^12=0
    linear_combination hp
  have hl1 : packedScalar x 12 1=(1:K) := by
    change (0:K)+x^0+0+0+0+0+0+0+0+0+0+0+0=(1:K)
    ring
  have h1 := packedFrameCheck_realize 12 (by decide) hcard (1:K) x 4179 1 0
    (by decide) hpoly hl1 _ releaseFrameCheck_12_1
  have hl2 : packedScalar x 12 2=x := by
    change (0:K)+0+x^1+0+0+0+0+0+0+0+0+0+0=x
    ring
  have ha := packedFrameCheck_realize 12 (by decide) hcard x x 4179 2 1
    (by decide) hpoly hl2 _ releaseFrameCheck_12_2
  have hl3 : packedScalar x 12 3=(x+1) := by
    change (0:K)+x^0+x^1+0+0+0+0+0+0+0+0+0+0=(x+1)
    ring
  have hb := packedFrameCheck_realize 12 (by decide) hcard (x+1) x 4179 3 0
    (by decide) hpoly hl3 _ releaseFrameCheck_12_3
  exact releaseFrame_certificate_12 hcard x hp h1 ha hb k hk

open Polynomial in
theorem releaseCertificate_7 [Fintype K] (hcard : Fintype.card K=2^7)
    (k : K) (hk : k≠0) : saturatedCertificate 7 k 65 := by
  have hd : degree (X^7+X+1 : (AlgebraicClosure K)[X]) ≠ 0 := by
    have hd0 : natDegree (X^7 : (AlgebraicClosure K)[X])=7 := by simp
    have hd1 : natDegree (X^7+X : (AlgebraicClosure K)[X])=7 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd0]
      rw [hd0]
      norm_num
    have hd2 : natDegree (X^7+X+1 : (AlgebraicClosure K)[X])=7 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd1]
      rw [hd1]
      norm_num
    intro hzero
    have he := hd2
    rw [eq_C_of_degree_le_zero hzero.le,natDegree_C] at he
    norm_num at he
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hd
  have he : a^7+a+1=0 := by simpa [IsRoot.def] using ha
  have hp : packedScalar a (7+1) 131=0 := by
    change (0:AlgebraicClosure K)+a^0+a^1+0+0+0+0+0+a^7=0
    linear_combination he
  obtain ⟨x,hx⟩ := packedRoot_descend 7 131 (by decide) hcard (by decide)
    (by decide +kernel) a hp
  refine releaseRoot_certificate_7 hcard x ?_ k hk
  apply (algebraMap K (AlgebraicClosure K)).injective
  simpa only [_root_.map_add,_root_.map_pow,_root_.map_one,_root_.map_zero,hx] using he

open Polynomial in
theorem releaseCertificate_8 [Fintype K] (hcard : Fintype.card K=2^8)
    (k : K) (hk : k≠0) : saturatedCertificate 8 k 90 := by
  have hd : degree (X^8+X^4+X^3+X+1 : (AlgebraicClosure K)[X]) ≠ 0 := by
    have hd0 : natDegree (X^8 : (AlgebraicClosure K)[X])=8 := by simp
    have hd1 : natDegree (X^8+X^4 : (AlgebraicClosure K)[X])=8 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd0]
      rw [hd0]
      norm_num
    have hd2 : natDegree (X^8+X^4+X^3 : (AlgebraicClosure K)[X])=8 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd1]
      rw [hd1]
      norm_num
    have hd3 : natDegree (X^8+X^4+X^3+X : (AlgebraicClosure K)[X])=8 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd2]
      rw [hd2]
      norm_num
    have hd4 : natDegree (X^8+X^4+X^3+X+1 : (AlgebraicClosure K)[X])=8 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd3]
      rw [hd3]
      norm_num
    intro hzero
    have he := hd4
    rw [eq_C_of_degree_le_zero hzero.le,natDegree_C] at he
    norm_num at he
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hd
  have he : a^8+a^4+a^3+a+1=0 := by simpa [IsRoot.def] using ha
  have hp : packedScalar a (8+1) 283=0 := by
    change (0:AlgebraicClosure K)+a^0+a^1+0+a^3+a^4+0+0+0+a^8=0
    linear_combination he
  obtain ⟨x,hx⟩ := packedRoot_descend 8 283 (by decide) hcard (by decide)
    (by decide +kernel) a hp
  refine releaseRoot_certificate_8 hcard x ?_ k hk
  apply (algebraMap K (AlgebraicClosure K)).injective
  simpa only [_root_.map_add,_root_.map_pow,_root_.map_one,_root_.map_zero,hx] using he

open Polynomial in
theorem releaseCertificate_9 [Fintype K] (hcard : Fintype.card K=2^9)
    (k : K) (hk : k≠0) : saturatedCertificate 9 k 119 := by
  have hd : degree (X^9+X^4+1 : (AlgebraicClosure K)[X]) ≠ 0 := by
    have hd0 : natDegree (X^9 : (AlgebraicClosure K)[X])=9 := by simp
    have hd1 : natDegree (X^9+X^4 : (AlgebraicClosure K)[X])=9 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd0]
      rw [hd0]
      norm_num
    have hd2 : natDegree (X^9+X^4+1 : (AlgebraicClosure K)[X])=9 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd1]
      rw [hd1]
      norm_num
    intro hzero
    have he := hd2
    rw [eq_C_of_degree_le_zero hzero.le,natDegree_C] at he
    norm_num at he
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hd
  have he : a^9+a^4+1=0 := by simpa [IsRoot.def] using ha
  have hp : packedScalar a (9+1) 529=0 := by
    change (0:AlgebraicClosure K)+a^0+0+0+0+a^4+0+0+0+0+a^9=0
    linear_combination he
  obtain ⟨x,hx⟩ := packedRoot_descend 9 529 (by decide) hcard (by decide)
    (by decide +kernel) a hp
  refine releaseRoot_certificate_9 hcard x ?_ k hk
  apply (algebraMap K (AlgebraicClosure K)).injective
  simpa only [_root_.map_add,_root_.map_pow,_root_.map_one,_root_.map_zero,hx] using he

open Polynomial in
theorem releaseCertificate_10 [Fintype K] (hcard : Fintype.card K=2^10)
    (k : K) (hk : k≠0) : saturatedCertificate 10 k 152 := by
  have hd : degree (X^10+X^3+1 : (AlgebraicClosure K)[X]) ≠ 0 := by
    have hd0 : natDegree (X^10 : (AlgebraicClosure K)[X])=10 := by simp
    have hd1 : natDegree (X^10+X^3 : (AlgebraicClosure K)[X])=10 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd0]
      rw [hd0]
      norm_num
    have hd2 : natDegree (X^10+X^3+1 : (AlgebraicClosure K)[X])=10 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd1]
      rw [hd1]
      norm_num
    intro hzero
    have he := hd2
    rw [eq_C_of_degree_le_zero hzero.le,natDegree_C] at he
    norm_num at he
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hd
  have he : a^10+a^3+1=0 := by simpa [IsRoot.def] using ha
  have hp : packedScalar a (10+1) 1033=0 := by
    change (0:AlgebraicClosure K)+a^0+0+0+a^3+0+0+0+0+0+0+a^10=0
    linear_combination he
  obtain ⟨x,hx⟩ := packedRoot_descend 10 1033 (by decide) hcard (by decide)
    (by decide +kernel) a hp
  refine releaseRoot_certificate_10 hcard x ?_ k hk
  apply (algebraMap K (AlgebraicClosure K)).injective
  simpa only [_root_.map_add,_root_.map_pow,_root_.map_one,_root_.map_zero,hx] using he

open Polynomial in
theorem releaseCertificate_11 [Fintype K] (hcard : Fintype.card K=2^11)
    (k : K) (hk : k≠0) : saturatedCertificate 11 k 189 := by
  have hd : degree (X^11+X^2+1 : (AlgebraicClosure K)[X]) ≠ 0 := by
    have hd0 : natDegree (X^11 : (AlgebraicClosure K)[X])=11 := by simp
    have hd1 : natDegree (X^11+X^2 : (AlgebraicClosure K)[X])=11 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd0]
      rw [hd0]
      norm_num
    have hd2 : natDegree (X^11+X^2+1 : (AlgebraicClosure K)[X])=11 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd1]
      rw [hd1]
      norm_num
    intro hzero
    have he := hd2
    rw [eq_C_of_degree_le_zero hzero.le,natDegree_C] at he
    norm_num at he
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hd
  have he : a^11+a^2+1=0 := by simpa [IsRoot.def] using ha
  have hp : packedScalar a (11+1) 2053=0 := by
    change (0:AlgebraicClosure K)+a^0+0+a^2+0+0+0+0+0+0+0+0+a^11=0
    linear_combination he
  obtain ⟨x,hx⟩ := packedRoot_descend 11 2053 (by decide) hcard (by decide)
    (by decide +kernel) a hp
  refine releaseRoot_certificate_11 hcard x ?_ k hk
  apply (algebraMap K (AlgebraicClosure K)).injective
  simpa only [_root_.map_add,_root_.map_pow,_root_.map_one,_root_.map_zero,hx] using he

open Polynomial in
theorem releaseCertificate_12 [Fintype K] (hcard : Fintype.card K=2^12)
    (k : K) (hk : k≠0) : saturatedCertificate 12 k 230 := by
  have hd : degree (X^12+X^6+X^4+X+1 : (AlgebraicClosure K)[X]) ≠ 0 := by
    have hd0 : natDegree (X^12 : (AlgebraicClosure K)[X])=12 := by simp
    have hd1 : natDegree (X^12+X^6 : (AlgebraicClosure K)[X])=12 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd0]
      rw [hd0]
      norm_num
    have hd2 : natDegree (X^12+X^6+X^4 : (AlgebraicClosure K)[X])=12 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd1]
      rw [hd1]
      norm_num
    have hd3 : natDegree (X^12+X^6+X^4+X : (AlgebraicClosure K)[X])=12 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd2]
      rw [hd2]
      norm_num
    have hd4 : natDegree (X^12+X^6+X^4+X+1 : (AlgebraicClosure K)[X])=12 := by
      rw [natDegree_add_eq_left_of_natDegree_lt,hd3]
      rw [hd3]
      norm_num
    intro hzero
    have he := hd4
    rw [eq_C_of_degree_le_zero hzero.le,natDegree_C] at he
    norm_num at he
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hd
  have he : a^12+a^6+a^4+a+1=0 := by simpa [IsRoot.def] using ha
  have hp : packedScalar a (12+1) 4179=0 := by
    change (0:AlgebraicClosure K)+a^0+a^1+0+0+a^4+0+a^6+0+0+0+0+0+a^12=0
    linear_combination he
  obtain ⟨x,hx⟩ := packedRoot_descend 12 4179 (by decide) hcard (by decide)
    (by decide +kernel) a hp
  refine releaseRoot_certificate_12 hcard x ?_ k hk
  apply (algebraMap K (AlgebraicClosure K)).injective
  simpa only [_root_.map_add,_root_.map_pow,_root_.map_one,_root_.map_zero,hx] using he


-- All finite conclusions share the checked polar bound. No scalar classification premise.
theorem finiteSaturated [Fintype K] (n : ℕ) (hn : 7 ≤ n) (hmax : n ≤ 12)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    saturatedCertificate n k (2*n^2-5*n+2) := by
  interval_cases n
  · exact releaseCertificate_7 hcard k hk
  · exact releaseCertificate_8 hcard k hk
  · exact releaseCertificate_9 hcard k hk
  · exact releaseCertificate_10 hcard k hk
  · exact releaseCertificate_11 hcard k hk
  · exact releaseCertificate_12 hcard k hk

theorem finiteCubic [Fintype K] (n : ℕ) (hn : 7 ≤ n) (hmax : n ≤ 12)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0)
    (S : (K × traceDual n k) → (K × traceDual n k) → (K × traceDual n k) → K)
    (hp : ∀ z, S z ∈ saturatedPolars n k)
    (hl : ∀ u v x y, S (u+v) x y=S u x y+S v x y)
    (h12 : ∀ u v w, S u v w=S v u w)
    (ha : ∀ u y, S u u y=0) :
    S=0 ∨ S=thirdAtZero (referenceLift n k) :=
  cubic_tensor_rigidity_fromPolars n hn hcard k hk
    (finitePolars n hn hmax hcard k hk) S hp hl h12 ha

theorem finiteTheorem3 [Fintype K] (n : ℕ) (hn : 7 ≤ n) (hmax : n ≤ 12)
    (hcard : Fintype.card K=2^n) (k : K) (hk : k≠0) :
    (∀ w : K, traceF n (w*k)=1 → ∀ P : (K × traceDual n k) → K,
      P ∈ signatureFiber n k ↔ ∃! p, ∀ z, P z=referenceLift n k z+explicitOffset n k w p z) ∧
    Nat.card (signatureFiber n k)=2^(4*n) ∧
    Nat.card (Quotient (fiberSetoid n k))=2 ∧
    (∀ P ∈ signatureFiber n k, ∃! e : Bool, translationAffine P (fiberRepresentative n k e)) ∧
    IsLeast {m : ℕ | ∃ p : Fin m → (K × traceDual n k) × (K × traceDual n k),
      (∀ i, independentProbe (p i).1 (p i).2) ∧ probeCertifies n k p} (2*n^2-5*n+2) ∧
    IsLeast (adaptiveProbeCosts n k) (2*n^2-5*n+2) ∧
    saturatedCertificate n k (2*n^2-5*n+2) := by
  have h := finitePolars n hn hmax hcard k hk
  exact ⟨fun w hw P => signatureFiber_explicit_iff_fromPolars n hn hcard k w hk h hw P,
    signatureFiber_card_fromPolars n hn hcard k hk h,
    signatureFiber_quotient_card_fromPolars n hn hcard k hk h,
    fun P hp => fiber_two_representatives_fromPolars n hn hcard k hk h P hp,
    exact_fixed_probe_minimum_fromPolars n hn hcard k hk h,
    exact_adaptive_probe_minimum_fromPolars n hn hcard k hk h,
    finiteSaturated n hn hmax hcard k hk⟩

-- Check the kernel dependency graph in addition to the axiom whitelist.
-- No theorem is introduced by this inspection.
set_option maxHeartbeats 30000000 in
run_cmd do
  let env := (← Lean.getEnv).checked.get
  let blocked : List Lean.Name := [``hypothesisQ_scalar, ``jointScalar_hypothesisQ,
    ``saturatedPolars_eq_range, ``saturated_polar_classification_forward,
    ``saturated_cross_translation, ``CoefficientBridge.low_gap_classification_from_polar,
    ``CoefficientBridge.paper001_classification, ``CoefficientBridge.paper001_apn_classification]
  let required : List Lean.Name := [``finitePolars, ``rankPivot_sound, ``rankCheck_ext,
    ``rankSamples_7_1,
    ``rankVerified_7_1,
    ``rankSamples_8_1,
    ``rankVerified_8_1,
    ``rankSamples_8_2,
    ``rankVerified_8_2,
    ``rankSamples_8_4,
    ``rankVerified_8_4,
    ``rankSamples_9_1,
    ``rankVerified_9_1,
    ``rankSamples_10_1,
    ``rankVerified_10_1,
    ``rankSamples_10_2,
    ``rankVerified_10_2,
    ``rankSamples_10_3,
    ``rankVerified_10_3,
    ``rankSamples_11_1,
    ``rankVerified_11_1,
    ``rankSamples_12_1,
    ``rankVerified_12_1,
    ``rankSamples_12_2,
    ``rankVerified_12_2,
    ``rankSamples_12_3,
    ``rankVerified_12_3]
  for root in [``finiteTheorem3, ``finiteCubic] do
    let mut todo : List Lean.Name := [root]
    let mut seen : Lean.NameSet := {}
    for _ in [:50000] do
      let c :: rest := todo | break
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      if blocked.contains c then
        throwError "Forbidden classification dependency {c} in {root}"
      let some info := env.find? c | throwError "Missing kernel declaration {c}"
      for a in info.getUsedConstantsAsSet do
        if a.toString.contains "HackingMath" then todo := a :: todo
    unless todo.isEmpty do throwError "Dependency walk exceeded budget"
    for a in required do
      unless seen.contains a do throwError "Missing finite dependency {a} in {root}"
    Lean.logInfo ("Finite dependency audit passed for " ++ root.toString)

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

#print axioms HackingMath.Paper002.signedCorrelation_zero_of_flip
#print axioms HackingMath.Paper002.trace_pairing_nonzero
#print axioms HackingMath.Paper002.traceDual_annihilator
#print axioms HackingMath.Paper002.traceDual_separates
#print axioms HackingMath.Paper002.reference_second_y_shift
#print axioms HackingMath.Paper002.reference_nonsingular_zero

#print axioms HackingMath.Paper002.signature_translation
#print axioms HackingMath.Paper002.affine_second_zero
#print axioms HackingMath.Paper002.signature_affine_add
#print axioms HackingMath.Paper002.xOffset_dependent_second_zero
#print axioms HackingMath.Paper002.xOffset_second_zero
#print axioms HackingMath.Paper002.signature_classified_xOffset
#print axioms HackingMath.Paper002.signature_translated_family

#print axioms HackingMath.Paper002.cubeB_add_right
#print axioms HackingMath.Paper002.mixedLinear_add
#print axioms HackingMath.Paper002.cube_first_expansion
#print axioms HackingMath.Paper002.reference_second_reduced
#print axioms HackingMath.Paper002.reference_correlation_formula
#print axioms HackingMath.Paper002.traceDual_card_double
#print axioms HackingMath.Paper002.traceDual_card

#print axioms HackingMath.Paper002.observationDomain_card
#print axioms HackingMath.Paper002.trace_character_exists
#print axioms HackingMath.Paper002.trace_character_unique
#print axioms HackingMath.Paper002.quotient_character_representation
#print axioms HackingMath.Paper002.reference_translate_x
#print axioms HackingMath.Paper002.classified_translate
#print axioms HackingMath.Paper002.signature_explicit_family

#print axioms HackingMath.Paper002.artinSchreier_kernel
#print axioms HackingMath.Paper002.joint_polar_identity
#print axioms HackingMath.Paper002.joint_discrepancy
#print axioms HackingMath.Paper002.joint_representatives_iff
#print axioms HackingMath.Paper002.joint_quotient_image_iff

#print axioms HackingMath.Paper002.gapPotential_polar
#print axioms HackingMath.Paper002.hypothesisQ_scalar
#print axioms HackingMath.Paper002.artinSchreier_add
#print axioms HackingMath.Paper002.artinSchreier_trace_zero
#print axioms HackingMath.Paper002.jointScalar_hypothesisQ

#print axioms HackingMath.Paper002.artinSchreier_eq_iff
#print axioms HackingMath.Paper002.translation_parameter_injective
#print axioms HackingMath.Paper002.artinSchreier_cubeB_expansion
#print axioms HackingMath.Paper002.reduced_coefficients_translation

#print axioms HackingMath.Paper002.bivariate_frobenius_unique
#print axioms HackingMath.Paper002.joint_vector_recombine
#print axioms HackingMath.Paper002.jointLeftCoeff_expansion

#print axioms HackingMath.Paper002.jointCyclicCoeff_expansion
#print axioms HackingMath.Paper002.jointCubeCoeff_expansion
#print axioms HackingMath.Paper002.jointGapCoeff_expansion

#print axioms HackingMath.Paper002.trace_coordinate_reconstruction
#print axioms HackingMath.Paper002.joint_vector_recombine_full
#print axioms HackingMath.Paper002.joint_coefficient_equality
#print axioms HackingMath.Paper002.joint_coefficient_support
#print axioms HackingMath.Paper002.joint_translation_of_recombined
#print axioms HackingMath.Paper002.joint_translation_additive_lift

#print axioms HackingMath.Paper002.traceProjection_fix
#print axioms HackingMath.Paper002.traceDual_character_normalized
#print axioms HackingMath.Paper002.traceDual_rep_eq_iff
#print axioms HackingMath.Paper002.traceDual_additive_lift
#print axioms HackingMath.Paper002.joint_translation_traceDual

#print axioms HackingMath.Paper002.saturated_of_mixed_zero
#print axioms HackingMath.Paper002.saturated_pure_x
#print axioms HackingMath.Paper002.saturated_pure_y
#print axioms HackingMath.Paper002.mixedLinear_pairing
#print axioms HackingMath.Paper002.saturated_cross_constraint

#print axioms HackingMath.Paper002.trace_frobenius_invariant
#print axioms HackingMath.Paper002.trace_artinAdj
#print axioms HackingMath.Paper002.jointWitness_pairing
#print axioms HackingMath.Paper002.joint_image_from_cross_constraint

#print axioms HackingMath.Paper002.saturated_cross_translation
#print axioms HackingMath.Paper002.saturated_polar_classification_forward
#print axioms HackingMath.Paper002.saturatedPair_iff
#print axioms HackingMath.Paper002.saturated_scalar_vanish
#print axioms HackingMath.Paper002.saturated_polar_classification_iff
#print axioms HackingMath.Paper002.scalar_polar_zero_parameters
#print axioms HackingMath.Paper002.explicitPolar
#print axioms HackingMath.Paper002.explicitPolar_injective
#print axioms HackingMath.Paper002.explicitPolar_range_card
#print axioms HackingMath.Paper002.saturatedPolars
#print axioms HackingMath.Paper002.explicitPolar_mem
#print axioms HackingMath.Paper002.saturatedPolars_eq_range
#print axioms HackingMath.Paper002.saturatedPolars_card
#print axioms HackingMath.Paper002.saturatedPolarGroup
#print axioms HackingMath.Paper002.saturatedPolarModule
#print axioms HackingMath.Paper002.saturatedPolar_finrank
#print axioms HackingMath.Paper002.quadraticPart
#print axioms HackingMath.Paper002.quadraticPart_bit
#print axioms HackingMath.Paper002.quadraticPart_polar
#print axioms HackingMath.Paper002.offsetLinear
#print axioms HackingMath.Paper002.explicitOffset
#print axioms HackingMath.Paper002.explicitOffset_polar
#print axioms HackingMath.Paper002.explicitOffset_injective
#print axioms HackingMath.Paper002.explicitOffset_range_card
#print axioms HackingMath.Paper002.explicitOffset_compatible
#print axioms HackingMath.Paper002.explicitOffset_bit
#print axioms HackingMath.Paper002.saturatedOffsetGroup
#print axioms HackingMath.Paper002.same_polar_affine
#print axioms HackingMath.Paper002.offsetLinear_exists
#print axioms HackingMath.Paper002.saturatedOffset_eq_range
#print axioms HackingMath.Paper002.saturatedOffset_card
#print axioms HackingMath.Paper002.saturatedOffsetModule
#print axioms HackingMath.Paper002.saturatedOffset_finrank
#print axioms HackingMath.Paper002.saturatedOffset_compatible
#print axioms HackingMath.Paper002.observationModule
#print axioms HackingMath.Paper002.wedgePair
#print axioms HackingMath.Paper002.wedgeSpan
#print axioms HackingMath.Paper002.wedgeSpan_annihilator_iff
#print axioms HackingMath.Paper002.readWedge
#print axioms HackingMath.Paper002.readWedge_injective
#print axioms HackingMath.Paper002.readWedge_properties
#print axioms HackingMath.Paper002.readWedge_exists
#print axioms HackingMath.Paper002.saturatedWedge_annihilator_card
#print axioms HackingMath.Paper002.binary_finrank_from_card
#print axioms HackingMath.Paper002.binary_rank_of_annihilator_card
#print axioms HackingMath.Paper002.saturatedWedge_rank
#print axioms HackingMath.Paper002.saturated_agreement_iff
#print axioms HackingMath.Paper002.secondDifference_split
#print axioms HackingMath.Paper002.secondDifference_constant_iff
#print axioms HackingMath.Paper002.saturatedOffset_mem_iff
#print axioms HackingMath.Paper002.signature_iff_saturated_of_quadratic_offset
#print axioms HackingMath.Paper002.reference_zero_probe
#print axioms HackingMath.Paper002.constant_second_nonzero
#print axioms HackingMath.Paper002.quadratic_candidate_excluded
#print axioms HackingMath.Paper002.firstDifference
#print axioms HackingMath.Paper002.second_first_commute
#print axioms HackingMath.Paper002.saturated_first_vanish
#print axioms HackingMath.Paper002.cubic_contraction_mem
#print axioms HackingMath.Paper002.quadratic_vanish_span
#print axioms HackingMath.Paper002.cubic_contraction_of_spanning
#print axioms HackingMath.Paper002.mixed_contraction_parameter
#print axioms HackingMath.Paper002.cubeB_zero_right
#print axioms HackingMath.Paper002.four_point_bound
#print axioms HackingMath.Paper002.cubeB_line_bound
#print axioms HackingMath.Paper002.mixed_kernel_forces_zero
#print axioms HackingMath.Paper002.mixed_has_zero
#print axioms HackingMath.Paper002.mixed_parameter_dichotomy
#print axioms HackingMath.Paper002.cubic_mixed_block
#print axioms HackingMath.Paper002.cubic_pure_block
#print axioms HackingMath.Paper002.thirdAtZero
#print axioms HackingMath.Paper002.reference_third
#print axioms HackingMath.Paper002.cubic_tensor_rigidity
#print axioms HackingMath.Paper002.thirdAtZero_swap
#print axioms HackingMath.Paper002.thirdAtZero_of_spanning
#print axioms HackingMath.Paper002.thirdAtZero_eq_zero_iff
#print axioms HackingMath.Paper002.thirdAtZero_add
#print axioms HackingMath.Paper002.cubic_probe_sufficiency
#print axioms HackingMath.Paper002.reference_third_radical
#print axioms HackingMath.Paper002.varyingDirections
#print axioms HackingMath.Paper002.varyingDirections_mem
#print axioms HackingMath.Paper002.firstDifference_twice
#print axioms HackingMath.Paper002.varyingDirections_lt
#print axioms HackingMath.Paper002.secondDifference_first_zero
#print axioms HackingMath.Paper002.thirdAtZero_of_constant_probes
#print axioms HackingMath.Paper002.spanning_degree_bound
#print axioms HackingMath.Paper002.spanning_probe_sufficiency
#print axioms HackingMath.Paper002.signatureFiber
#print axioms HackingMath.Paper002.translateOffset
#print axioms HackingMath.Paper002.signatureFiber_eq_range
#print axioms HackingMath.Paper002.signatureFiber_card
#print axioms HackingMath.Paper002.translationAffine
#print axioms HackingMath.Paper002.translationAffine_iff
#print axioms HackingMath.Paper002.fiberRepresentative
#print axioms HackingMath.Paper002.fiberRepresentative_formula
#print axioms HackingMath.Paper002.quadraticPart_mem
#print axioms HackingMath.Paper002.fiberRepresentative_mem
#print axioms HackingMath.Paper002.representative_second
#print axioms HackingMath.Paper002.fiber_two_representatives
#print axioms HackingMath.Paper002.fiberSetoid
#print axioms HackingMath.Paper002.signatureFiber_quotient_card
#print axioms HackingMath.Paper002.binary_polar_primitive
#print axioms HackingMath.Paper002.binary_probe_dimension
#print axioms HackingMath.Paper002.probeCertifies
#print axioms HackingMath.Paper002.reference_zero_of_not_saturated
#print axioms HackingMath.Paper002.probeWedgeMap
#print axioms HackingMath.Paper002.probeWedgeMap_pos
#print axioms HackingMath.Paper002.probeWedgeMap_neg
#print axioms HackingMath.Paper002.wedge_primitive
#print axioms HackingMath.Paper002.certifying_probe_kernel
#print axioms HackingMath.Paper002.certifying_probe_not_surjective
#print axioms HackingMath.Paper002.fixed_probe_lower_bound
#print axioms HackingMath.Paper002.independentProbe
#print axioms HackingMath.Paper002.independent_of_wedge_ne_zero
#print axioms HackingMath.Paper002.wedge_basis_probes
#print axioms HackingMath.Paper002.independent_zero_probe
#print axioms HackingMath.Paper002.optimal_probe_family
#print axioms HackingMath.Paper002.aggregate_probe_count
#print axioms HackingMath.Paper002.exact_fixed_probe_minimum
#print axioms HackingMath.Paper002.acceptingPath
#print axioms HackingMath.Paper002.acceptingPath_replay
#print axioms HackingMath.Paper002.reference_path_certifies
#print axioms HackingMath.Paper002.deterministic_adaptive_probe_lower_bound
#print axioms HackingMath.Paper002.scheduledQuery
#print axioms HackingMath.Paper002.scheduled_path_iff
#print axioms HackingMath.Paper002.adaptiveProbeCosts
#print axioms HackingMath.Paper002.fixed_schedule_adaptive_cost
#print axioms HackingMath.Paper002.exact_adaptive_probe_minimum
#print axioms HackingMath.Paper002.signatureFiber_explicit_iff
#print axioms HackingMath.Paper002.bitSign
#print axioms HackingMath.Paper002.secondDifference
#print axioms HackingMath.Paper002.signedCorrelation
#print axioms HackingMath.Paper002.referenceLift
#print axioms HackingMath.Paper002.sameSignature
#print axioms HackingMath.Paper002.cubeB
#print axioms HackingMath.Paper002.mixedLinear
#print axioms HackingMath.Paper002.mixedConstant
#print axioms HackingMath.Paper002.referenceExpected
#print axioms HackingMath.Paper002.crossOffset
#print axioms HackingMath.Paper002.translationLinear
#print axioms HackingMath.Paper002.artinSchreier
#print axioms HackingMath.Paper002.gapPotential
#print axioms HackingMath.Paper002.jointScalarPolar
#print axioms HackingMath.Paper002.jointLeftCoeff
#print axioms HackingMath.Paper002.jointShift
#print axioms HackingMath.Paper002.jointCyclicCoeff
#print axioms HackingMath.Paper002.traceProjection
#print axioms HackingMath.Paper002.saturatedPair
#print axioms HackingMath.Paper002.artinAdj
#print axioms HackingMath.Paper002.jointWitnessD
#print axioms HackingMath.Paper002.quadratic_wedge_representation
#print axioms HackingMath.Paper002.signature_of_matching_third
#print axioms HackingMath.Paper002.quadratic_wedge_relation
#print axioms HackingMath.Paper002.saturated_certificate_of_odd_relation
#print axioms HackingMath.Paper002.cubeScale
#print axioms HackingMath.Paper002.cubeScale_reference
#print axioms HackingMath.Paper002.correlation_pullback
#print axioms HackingMath.Paper002.cubeScale_correlation
#print axioms HackingMath.Paper002.saturatedCertificate
#print axioms HackingMath.Paper002.saturatedCertificate_scale
#print axioms HackingMath.Paper002.equal_cube_character
#print axioms HackingMath.Paper002.cube_character_trichotomy
#print axioms HackingMath.Paper002.saturatedCertificate_three_reps
#print axioms HackingMath.Paper002.saturatedCertificate_odd_cases
#print axioms HackingMath.Paper002.saturatedCertificate_character_pair
#print axioms HackingMath.Paper002.release_characters_8
#print axioms HackingMath.Paper002.release_characters_10
#print axioms HackingMath.Paper002.release_characters_12
#print axioms HackingMath.Paper002.saturatedCertificate_release_8
#print axioms HackingMath.Paper002.saturatedCertificate_release_10
#print axioms HackingMath.Paper002.saturatedCertificate_release_12
#print axioms HackingMath.Paper002.binaryWedgeRow
#print axioms HackingMath.Paper002.binaryWedgeRow_bit
#print axioms HackingMath.Paper002.binaryWedgeRow_fold
#print axioms HackingMath.Paper002.packedRelationCheck
#print axioms HackingMath.Paper002.packedRelationCheck_sound
#print axioms HackingMath.Paper002.releaseRows_7_1
#print axioms HackingMath.Paper002.releaseRelation_7_1
#print axioms HackingMath.Paper002.releaseRows_8_1
#print axioms HackingMath.Paper002.releaseRelation_8_1
#print axioms HackingMath.Paper002.releaseRows_8_2
#print axioms HackingMath.Paper002.releaseRelation_8_2
#print axioms HackingMath.Paper002.releaseRows_8_4
#print axioms HackingMath.Paper002.releaseRelation_8_4
#print axioms HackingMath.Paper002.releaseRows_9_1
#print axioms HackingMath.Paper002.releaseRelation_9_1
#print axioms HackingMath.Paper002.releaseRows_10_1
#print axioms HackingMath.Paper002.releaseRelation_10_1
#print axioms HackingMath.Paper002.releaseRows_10_2
#print axioms HackingMath.Paper002.releaseRelation_10_2
#print axioms HackingMath.Paper002.releaseRows_10_3
#print axioms HackingMath.Paper002.releaseRelation_10_3
#print axioms HackingMath.Paper002.releaseRows_11_1
#print axioms HackingMath.Paper002.releaseRelation_11_1
#print axioms HackingMath.Paper002.releaseRows_12_1
#print axioms HackingMath.Paper002.releaseRelation_12_1
#print axioms HackingMath.Paper002.releaseRows_12_2
#print axioms HackingMath.Paper002.releaseRelation_12_2
#print axioms HackingMath.Paper002.releaseRows_12_3
#print axioms HackingMath.Paper002.releaseRelation_12_3
#print axioms HackingMath.Paper002.unpackDirection
#print axioms HackingMath.Paper002.unpackDirection_zero
#print axioms HackingMath.Paper002.unpackDirection_xor
#print axioms HackingMath.Paper002.wedgePair_add_left
#print axioms HackingMath.Paper002.wedgePair_add_right
#print axioms HackingMath.Paper002.wedgePair_diag
#print axioms HackingMath.Paper002.wedgePair_right_zero
#print axioms HackingMath.Paper002.wedgePair_swap
#print axioms HackingMath.Paper002.unpackDirection_wedge_step
#print axioms HackingMath.Paper002.packed_wedge_sum_step
#print axioms HackingMath.Paper002.packed_wedge_sum_zero
#print axioms HackingMath.Paper002.packedRelationCheck_wedge
#print axioms HackingMath.Paper002.packedParity
#print axioms HackingMath.Paper002.packedParity_xor
#print axioms HackingMath.Paper002.packedRelationCheck_obstruction
#print axioms HackingMath.Paper002.quadratic_agreement_span
#print axioms HackingMath.Paper002.secondDifference_distinguishes_independent
#print axioms HackingMath.Paper002.common_separating_probe
#print axioms HackingMath.Paper002.saturatedCertificate_of_obstruction
#print axioms HackingMath.Paper002.realizesPackedRows
#print axioms HackingMath.Paper002.saturatedCertificate_of_packed
#print axioms HackingMath.Paper002.reference_third_add_left
#print axioms HackingMath.Paper002.reference_affine_samples
#print axioms HackingMath.Paper002.releaseSamples
#print axioms HackingMath.Paper002.releaseSamples_realize
#print axioms HackingMath.Paper002.saturatedCertificate_of_samples
#print axioms HackingMath.Paper002.releaseSamples_certificate_7
#print axioms HackingMath.Paper002.releaseSamples_certificate_8
#print axioms HackingMath.Paper002.releaseSamples_certificate_9
#print axioms HackingMath.Paper002.releaseSamples_certificate_10
#print axioms HackingMath.Paper002.releaseSamples_certificate_11
#print axioms HackingMath.Paper002.releaseSamples_certificate_12
#print axioms HackingMath.Paper002.packedMulLoop
#print axioms HackingMath.Paper002.packedCube
#print axioms HackingMath.Paper002.packedProjection
#print axioms HackingMath.Paper002.packedParity16
#print axioms HackingMath.Paper002.packedReference
#print axioms HackingMath.Paper002.packedFourPoint
#print axioms HackingMath.Paper002.packedSampleCheck
#print axioms HackingMath.Paper002.unpackDirection_single
#print axioms HackingMath.Paper002.packedChart
#print axioms HackingMath.Paper002.packedFourPoint_correct
#print axioms HackingMath.Paper002.packedSampleCheck_realize
#print axioms HackingMath.Paper002.releaseSampleCheck_7_1
#print axioms HackingMath.Paper002.releaseSampleCheck_8_1
#print axioms HackingMath.Paper002.releaseSampleCheck_8_2
#print axioms HackingMath.Paper002.releaseSampleCheck_8_4
#print axioms HackingMath.Paper002.releaseSampleCheck_9_1
#print axioms HackingMath.Paper002.releaseSampleCheck_10_1
#print axioms HackingMath.Paper002.releaseSampleCheck_10_2
#print axioms HackingMath.Paper002.releaseSampleCheck_10_3
#print axioms HackingMath.Paper002.releaseSampleCheck_11_1
#print axioms HackingMath.Paper002.releaseSampleCheck_12_1
#print axioms HackingMath.Paper002.releaseSampleCheck_12_2
#print axioms HackingMath.Paper002.releaseSampleCheck_12_3
#print axioms HackingMath.Paper002.packedScalar
#print axioms HackingMath.Paper002.packedScalar_succ
#print axioms HackingMath.Paper002.packedScalar_zero
#print axioms HackingMath.Paper002.packedScalar_xor
#print axioms HackingMath.Paper002.packedScalar_shift
#print axioms HackingMath.Paper002.packedScalar_tail
#print axioms HackingMath.Paper002.packedScalar_reduce
#print axioms HackingMath.Paper002.packedMulLoop_correct
#print axioms HackingMath.Paper002.packedCube_correct
#print axioms HackingMath.Paper002.packedLow_succ
#print axioms HackingMath.Paper002.packedLow_apply
#print axioms HackingMath.Paper002.unpackDirection_apply
#print axioms HackingMath.Paper002.packedScalar_low
#print axioms HackingMath.Paper002.packedProjection_xor
#print axioms HackingMath.Paper002.packedParity16_xor
#print axioms HackingMath.Paper002.packedDot_left
#print axioms HackingMath.Paper002.packedDot_right
#print axioms HackingMath.Paper002.releaseFrame
#print axioms HackingMath.Paper002.packedScalar_extend
#print axioms HackingMath.Paper002.releaseFrame_chart
#print axioms HackingMath.Paper002.releaseFrame_samples
#print axioms HackingMath.Paper002.releaseFrame_certificate_7
#print axioms HackingMath.Paper002.releaseFrame_certificate_8
#print axioms HackingMath.Paper002.releaseFrame_certificate_9
#print axioms HackingMath.Paper002.releaseFrame_certificate_10
#print axioms HackingMath.Paper002.releaseFrame_certificate_11
#print axioms HackingMath.Paper002.releaseFrame_certificate_12
#print axioms HackingMath.Paper002.packedLow
#print axioms HackingMath.Paper002.packedDot
#print axioms HackingMath.Paper002.packedTraceLoop
#print axioms HackingMath.Paper002.packedTraceLoop_correct
#print axioms HackingMath.Paper002.packedTraceProduct
#print axioms HackingMath.Paper002.packedTraceProduct_correct
#print axioms HackingMath.Paper002.packedScalar_one
#print axioms HackingMath.Paper002.unpackDirection_coordinate
#print axioms HackingMath.Paper002.unpackDirection_cover
#print axioms HackingMath.Paper002.packedFrameX
#print axioms HackingMath.Paper002.packedFrameY
#print axioms HackingMath.Paper002.packedFrameCheck
#print axioms HackingMath.Paper002.packedFrameCheck_realize
#print axioms HackingMath.Paper002.releaseFrameCheck_7_1
#print axioms HackingMath.Paper002.releaseFrameCheck_8_1
#print axioms HackingMath.Paper002.releaseFrameCheck_8_2
#print axioms HackingMath.Paper002.releaseFrameCheck_8_4
#print axioms HackingMath.Paper002.releaseFrameCheck_9_1
#print axioms HackingMath.Paper002.releaseFrameCheck_10_1
#print axioms HackingMath.Paper002.releaseFrameCheck_10_2
#print axioms HackingMath.Paper002.releaseFrameCheck_10_3
#print axioms HackingMath.Paper002.releaseFrameCheck_11_1
#print axioms HackingMath.Paper002.releaseFrameCheck_12_1
#print axioms HackingMath.Paper002.releaseFrameCheck_12_2
#print axioms HackingMath.Paper002.releaseFrameCheck_12_3
#print axioms HackingMath.Paper002.releaseRoot_certificate_7
#print axioms HackingMath.Paper002.releaseRoot_certificate_8
#print axioms HackingMath.Paper002.releaseRoot_certificate_9
#print axioms HackingMath.Paper002.releaseRoot_certificate_10
#print axioms HackingMath.Paper002.releaseRoot_certificate_11
#print axioms HackingMath.Paper002.releaseRoot_certificate_12
#print axioms HackingMath.Paper002.packedSquares
#print axioms HackingMath.Paper002.packedSquares_correct
#print axioms HackingMath.Paper002.packedRoot_descend
#print axioms HackingMath.Paper002.releaseCertificate_7
#print axioms HackingMath.Paper002.releaseCertificate_8
#print axioms HackingMath.Paper002.releaseCertificate_9
#print axioms HackingMath.Paper002.releaseCertificate_10
#print axioms HackingMath.Paper002.releaseCertificate_11
#print axioms HackingMath.Paper002.releaseCertificate_12
#print axioms HackingMath.Paper002.rankWidth
#print axioms HackingMath.Paper002.rankWord
#print axioms HackingMath.Paper002.rankPivot
#print axioms HackingMath.Paper002.rankComplement
#print axioms HackingMath.Paper002.rankObserved
#print axioms HackingMath.Paper002.rankCheck
#print axioms HackingMath.Paper002.rankPivot_sound
#print axioms HackingMath.Paper002.rankWord_bound
#print axioms HackingMath.Paper002.rankRows_7_1
#print axioms HackingMath.Paper002.rankVerified_7_1
#print axioms HackingMath.Paper002.rankRows_8_1
#print axioms HackingMath.Paper002.rankVerified_8_1
#print axioms HackingMath.Paper002.rankRows_8_2
#print axioms HackingMath.Paper002.rankVerified_8_2
#print axioms HackingMath.Paper002.rankRows_8_4
#print axioms HackingMath.Paper002.rankVerified_8_4
#print axioms HackingMath.Paper002.rankRows_9_1
#print axioms HackingMath.Paper002.rankVerified_9_1
#print axioms HackingMath.Paper002.rankRows_10_1
#print axioms HackingMath.Paper002.rankVerified_10_1
#print axioms HackingMath.Paper002.rankRows_10_2
#print axioms HackingMath.Paper002.rankVerified_10_2
#print axioms HackingMath.Paper002.rankRows_10_3
#print axioms HackingMath.Paper002.rankVerified_10_3
#print axioms HackingMath.Paper002.rankRows_11_1
#print axioms HackingMath.Paper002.rankVerified_11_1
#print axioms HackingMath.Paper002.rankRows_12_1
#print axioms HackingMath.Paper002.rankVerified_12_1
#print axioms HackingMath.Paper002.rankRows_12_2
#print axioms HackingMath.Paper002.rankVerified_12_2
#print axioms HackingMath.Paper002.rankRows_12_3
#print axioms HackingMath.Paper002.rankVerified_12_3
#print axioms HackingMath.Paper002.rankSamples_7_1
#print axioms HackingMath.Paper002.rankSamples_8_1
#print axioms HackingMath.Paper002.rankSamples_8_2
#print axioms HackingMath.Paper002.rankSamples_8_4
#print axioms HackingMath.Paper002.rankSamples_9_1
#print axioms HackingMath.Paper002.rankSamples_10_1
#print axioms HackingMath.Paper002.rankSamples_10_2
#print axioms HackingMath.Paper002.rankSamples_10_3
#print axioms HackingMath.Paper002.rankSamples_11_1
#print axioms HackingMath.Paper002.rankSamples_12_1
#print axioms HackingMath.Paper002.rankSamples_12_2
#print axioms HackingMath.Paper002.rankSamples_12_3
#print axioms HackingMath.Paper002.mixed_contraction_parameter_fromPolars
#print axioms HackingMath.Paper002.cubic_pure_block_fromPolars
#print axioms HackingMath.Paper002.saturatedPolars_card_fromPolars
#print axioms HackingMath.Paper002.saturatedPolar_finrank_fromPolars
#print axioms HackingMath.Paper002.saturatedOffset_eq_range_fromPolars
#print axioms HackingMath.Paper002.saturatedOffset_card_fromPolars
#print axioms HackingMath.Paper002.saturatedOffset_finrank_fromPolars
#print axioms HackingMath.Paper002.saturatedWedge_annihilator_card_fromPolars
#print axioms HackingMath.Paper002.saturatedWedge_rank_fromPolars
#print axioms HackingMath.Paper002.cubic_mixed_block_fromPolars
#print axioms HackingMath.Paper002.cubic_tensor_rigidity_fromPolars
#print axioms HackingMath.Paper002.thirdAtZero_of_spanning_fromPolars
#print axioms HackingMath.Paper002.cubic_probe_sufficiency_fromPolars
#print axioms HackingMath.Paper002.thirdAtZero_of_constant_probes_fromPolars
#print axioms HackingMath.Paper002.spanning_degree_bound_fromPolars
#print axioms HackingMath.Paper002.spanning_probe_sufficiency_fromPolars
#print axioms HackingMath.Paper002.signatureFiber_eq_range_fromPolars
#print axioms HackingMath.Paper002.signatureFiber_card_fromPolars
#print axioms HackingMath.Paper002.fiberRepresentative_mem_fromPolars
#print axioms HackingMath.Paper002.fiber_two_representatives_fromPolars
#print axioms HackingMath.Paper002.signatureFiber_quotient_card_fromPolars
#print axioms HackingMath.Paper002.fixed_probe_lower_bound_fromPolars
#print axioms HackingMath.Paper002.optimal_probe_family_fromPolars
#print axioms HackingMath.Paper002.exact_fixed_probe_minimum_fromPolars
#print axioms HackingMath.Paper002.deterministic_adaptive_probe_lower_bound_fromPolars
#print axioms HackingMath.Paper002.exact_adaptive_probe_minimum_fromPolars
#print axioms HackingMath.Paper002.signatureFiber_explicit_iff_fromPolars
#print axioms HackingMath.Paper002.saturated_certificate_of_odd_relation_fromPolars
#print axioms HackingMath.Paper002.saturatedCertificate_of_obstruction_fromPolars
#print axioms HackingMath.Paper002.saturatedCertificate_of_packed_fromPolars
#print axioms HackingMath.Paper002.saturatedCertificate_of_samples_fromPolars
#print axioms HackingMath.Paper002.rankDecode
#print axioms HackingMath.Paper002.rankDecode_xor
#print axioms HackingMath.Paper002.rankDecode_zero
#print axioms HackingMath.Paper002.rankDecode_word
#print axioms HackingMath.Paper002.rankCheck_ext
#print axioms HackingMath.Paper002.rankBound
#print axioms HackingMath.Paper002.rankBound_of_samples
#print axioms HackingMath.Paper002.rankBound_scale
#print axioms HackingMath.Paper002.rankBound_polars
#print axioms HackingMath.Paper002.rankBound_three_reps
#print axioms HackingMath.Paper002.rankBound_odd_cases
#print axioms HackingMath.Paper002.rankBound_character_pair
#print axioms HackingMath.Paper002.rankBound_release_8
#print axioms HackingMath.Paper002.rankBound_release_10
#print axioms HackingMath.Paper002.rankBound_release_12
#print axioms HackingMath.Paper002.rankRoot_7
#print axioms HackingMath.Paper002.rankFinite_7
#print axioms HackingMath.Paper002.rankRoot_8
#print axioms HackingMath.Paper002.rankFinite_8
#print axioms HackingMath.Paper002.rankRoot_9
#print axioms HackingMath.Paper002.rankFinite_9
#print axioms HackingMath.Paper002.rankRoot_10
#print axioms HackingMath.Paper002.rankFinite_10
#print axioms HackingMath.Paper002.rankRoot_11
#print axioms HackingMath.Paper002.rankFinite_11
#print axioms HackingMath.Paper002.rankRoot_12
#print axioms HackingMath.Paper002.rankFinite_12
#print axioms HackingMath.Paper002.finitePolars
#print axioms HackingMath.Paper002.finiteSaturated
#print axioms HackingMath.Paper002.finiteCubic
#print axioms HackingMath.Paper002.finiteTheorem3
