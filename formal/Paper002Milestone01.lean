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


-- Section 3, equation (1). The scalar model of quotienting by 0,k
-- is the additive Artin-Schreier map z |-> z^2+k*z.
def quotientAS (k z : K) : K := z^2+k*z

theorem quotientAS_add (k x y : K) :
    quotientAS k (x+y)=quotientAS k x+quotientAS k y := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  unfold quotientAS
  linear_combination (x*y)*h2

theorem quotientAS_kernel (k z : K) :
    quotientAS k z=0 ↔ z=0 ∨ z=k := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have he : quotientAS k z=z*(z+k) := by unfold quotientAS; ring
  rw [he,mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      linear_combination h-k*h2
  · rintro (h | h)
    · exact Or.inl h
    · right
      rw [h]
      linear_combination k*h2

theorem quotientAS_same_iff (k v w : K) :
    quotientAS k v=quotientAS k w ↔ v+w=0 ∨ v+w=k := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  rw [← quotientAS_kernel k (v+w),quotientAS_add]
  constructor
  · intro h
    rw [h]
    linear_combination quotientAS k w*h2
  · intro h
    linear_combination h-quotientAS k w*h2

theorem quotientAS_trace_zero [Fintype K] (n : ℕ)
    (hcard : Fintype.card K=2^n) (k z : K) (hk : k≠0) :
    traceF n (quotientAS k z/k^2)=0 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have hp : ∀ x : K, x^(2^n)=x := by
    intro x
    rw [← hcard]
    exact FiniteField.pow_card x
  have he : quotientAS k z/k^2=(z/k)^2+z/k := by
    unfold quotientAS
    field_simp [hk] <;> ring
  rw [he]
  exact coboundary_trace_zero h2 (traceF n) (traceF_add h2 n)
    (traceF_square n hp) (z/k)

theorem cubeB_symm (a b : K) : cubeB a b=cubeB b a := by
  unfold cubeB
  ring

theorem cubeB_joint_identity (a b t : K) :
    b*cubeB a t+a*cubeB b t=cubeB a b*t := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  unfold cubeB
  linear_combination (a*b*t^2)*h2

theorem quotientAS_cube_expansion (k a t : K) :
    quotientAS k (cubeB a t)=
      k*t^2*a+(t^4+k*t)*a^2+t^2*a^4 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  unfold quotientAS cubeB
  linear_combination (a^3*t^3)*h2

theorem joint_image_scalar_identity (k a b t : K)
    (hab : cubeB a b=k) :
    b^2*quotientAS k (cubeB a t)+a^2*quotientAS k (cubeB b t)=0 := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  rw [quotientAS_cube_expansion,quotientAS_cube_expansion]
  unfold cubeB at hab
  have hsum : b^2*(k*t^2*a+(t^4+k*t)*a^2+t^2*a^4)+
      a^2*(k*t^2*b+(t^4+k*t)*b^2+t^2*b^4)=
      (a*b*(a+b))*t^2*(k+a*b*(a+b))+
        2*a^2*b^2*((t^4+k*t)-a*b*t^2) := by ring
  rw [hsum,hab]
  linear_combination (k^2*t^2+a^2*b^2*((t^4+k*t)-a*b*t^2))*h2

-- Converse: a representative pair satisfying equation (1) is in the
-- actual joint image, not merely the quotient image.
theorem joint_image_scalar_converse (k a b v w : K) (hk : k≠0)
    (hab : cubeB a b=k)
    (he : b^2*quotientAS k v+a^2*quotientAS k w=0) :
    ∃ t : K, cubeB a t=v ∧ cubeB b t=w := by
  have h2 : (2:K)=0 := CharP.cast_eq_zero K 2
  have ha : a≠0 := by
    intro h
    rw [h] at hab
    simp [cubeB] at hab
    exact hk hab.symm
  let t := (b*v+a*w)/k
  have ht : k*t=b*v+a*w := by
    dsimp [t]
    field_simp [hk]
  have hfirst : cubeB a t=v := by
    have heq : k^2*cubeB a t=k^2*v := by
      have hkt : k*t=b*v+a*w := ht
      have hkt2 : k^2*t^2=(b*v+a*w)^2 := by
        rw [← mul_pow,hkt]
      have hcleared : k^2*cubeB a t =
          a^2*k*(b*v+a*w)+a*(b*v+a*w)^2 := by
        unfold cubeB
        linear_combination a^2*k*hkt+a*hkt2
      rw [hcleared]
      unfold cubeB at hab
      unfold quotientAS at he
      linear_combination a*he+v*k*hab+
        (a^2*b*v*w-a*b^2*k*v)*h2
    exact mul_left_cancel₀ (pow_ne_zero 2 hk) heq
  have hj := cubeB_joint_identity a b t
  rw [hfirst,hab,ht] at hj
  exact ⟨t,hfirst,mul_left_cancel₀ ha (add_left_cancel hj)⟩

theorem joint_image_equation_iff (k a b v w : K) (hk : k≠0)
    (hab : cubeB a b=k) :
    (∃ t : K, quotientAS k (cubeB a t)=quotientAS k v ∧
      quotientAS k (cubeB b t)=quotientAS k w) ↔
      b^2*quotientAS k v+a^2*quotientAS k w=0 := by
  constructor
  · rintro ⟨t,hv,hw⟩
    rw [← hv,← hw]
    exact joint_image_scalar_identity k a b t hab
  · intro he
    obtain ⟨t,hv,hw⟩ := joint_image_scalar_converse k a b v w hk hab he
    exact ⟨t,congrArg (quotientAS k) hv,congrArg (quotientAS k) hw⟩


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

#print axioms HackingMath.Paper002.quotientAS_add
#print axioms HackingMath.Paper002.quotientAS_kernel
#print axioms HackingMath.Paper002.quotientAS_same_iff
#print axioms HackingMath.Paper002.quotientAS_trace_zero
#print axioms HackingMath.Paper002.cubeB_symm
#print axioms HackingMath.Paper002.cubeB_joint_identity
#print axioms HackingMath.Paper002.quotientAS_cube_expansion
#print axioms HackingMath.Paper002.joint_image_scalar_identity
#print axioms HackingMath.Paper002.joint_image_scalar_converse
#print axioms HackingMath.Paper002.joint_image_equation_iff
