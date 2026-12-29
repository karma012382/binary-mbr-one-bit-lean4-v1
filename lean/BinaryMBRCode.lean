import BinaryMBRModel
namespace BinaryMBR
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem splitTrue {a b : Bool} (e : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | exact Bool.noConfusion e

theorem separate (l : List Nat) (x : Nat) (h : avoids x l = true) :
    ¬ attainable x l := by
  induction l generalizing x with
  | nil =>
    intro e
    change x = 0 at e
    cases e
    exact Bool.noConfusion h
  | cons a l ih =>
    have hs := splitTrue h
    exact Or.rec (ih x hs.left) (ih (sumBits 6 x a) hs.right)

theorem sound (l : List Nat) (h : free l = true) : ¬ undetected l := by
  induction l with
  | nil => intro e; exact e
  | cons a l ih =>
    have hs := splitTrue h
    exact Or.rec (separate l a hs.left) (ih hs.right)

theorem allPass {α : Type} (f : α → Bool) (l : List α) (h : l.all f = true)
    (s : α) (hs : s ∈ l) : f s = true := by
  induction l with
  | nil => cases hs
  | cons a l ih =>
    have hh := splitTrue h
    cases hs with
    | head => exact hh.left
    | tail _ e => exact ih hh.right e

theorem correct_of_test (H : Nat → Nat → Nat) (c : Nat) (V : List Nat)
    (h : tests H c V = true) : corrects H c V :=
  fun s hs => sound _ (allPass (fun w => free (columns H w)) (choose c V) h s hs)

theorem exact_transfer (i j : Nat) (f : Nat → Nat → Bool) :
    transfer i j f = nodeBit f i j := by
  unfold transfer nodeBit
  cases Nat.lt_trichotomy i j with
  | inl h => rw [ite_eq_left h, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt h))]
  | inr h =>
    cases h with
    | inl e => cases e; rfl
    | inr h => rw [ite_eq_left h, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt h))]

def V8 : List Nat := [0,1,2,3,4,5,6,7]

def Hcols : List Nat :=
  [9,17,20,53,31,21,58,42,10,11,25,37,52,60,44,46,34,27,51,59,63,38,30,54,23,39,13,41]

def pos (i j : Nat) : Nat := 7*i - i*(i-1)/2 + (j-i-1)

def H8 (i j : Nat) : Nat := atCol Hcols (pos i j)

def H3 (i j : Nat) : Nat := atCol [0,1,5,6,7,2,3,4] (sumBits 3 i j)

theorem all70 : tests H8 4 V8 = true := by rfl
theorem all56 : tests H3 3 V8 = true := by rfl
theorem decode4 : corrects H8 4 V8 := correct_of_test _ _ _ all70
theorem decode5 : corrects H3 3 V8 := correct_of_test _ _ _ all56
end BinaryMBR

namespace BinaryMBR
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

-- Check the binary systematic generator by rows against all parity equations.
def Gcols : List Nat :=
  [4101520,1620785,365945,2815971,1048079,4153205] ++ (List.range 22).map (fun k => 2^k)

def syndrome (r : Nat) (hs gs : List Nat) : Nat :=
  match hs with
  | [] => 0
  | h :: t =>
    let s := syndrome r t gs.tail
    if ((atCol gs 0) / 2^r)%2 = 1 then sumBits 6 h s else s
termination_by structural hs

theorem ghZero : ((List.range 22).map fun r => syndrome r Hcols Gcols) =
    List.replicate 22 0 := by rfl

theorem pivots : free (Hcols.take 6) = true := by rfl
theorem hSize : Hcols.length = 28 := by rfl
theorem tailIdentity : Gcols.drop 6 = (List.range 22).map (fun r => 2^r) := by rfl

def loss (z : Nat) (s : List Nat) : Bool :=
  !avoids z (columns H8 (s ++ [7]))

theorem all63 :
    (List.range 64 |>.drop 1).all (fun z => (choose 2 (List.range 7)).any (loss z)) = true := by
  rfl

theorem somePass {α : Type} (f : α → Bool) (l : List α) (h : l.any f = true) :
    ∃ s, s ∈ l ∧ f s = true := by
  induction l with
  | nil => exact Bool.noConfusion h
  | cons a l ih =>
    cases ha : f a with
    | true => exact ⟨a, .head _, ha⟩
    | false =>
      change (f a || l.any f) = true at h
      rw [ha] at h
      obtain ⟨b,hb,hf⟩ := ih h
      exact ⟨b, .tail a hb, hf⟩

theorem collision (l : List Nat) (x : Nat) (h : (!avoids x l) = true) :
    attainable x l := by
  induction l generalizing x with
  | nil =>
    cases x with
    | zero => exact rfl
    | succ x => exact Bool.noConfusion h
  | cons a l ih =>
    cases ha : avoids x l with
    | false => exact Or.inl (ih x (congrArg Bool.not ha))
    | true =>
      change (!(avoids x l && avoids (sumBits 6 x a) l)) = true at h
      rw [ha] at h
      exact Or.inr (ih _ h)

theorem addMore (l tail : List Nat) (x : Nat) (h : attainable x l) :
    attainable x (l ++ tail) := by
  induction l generalizing x with
  | nil =>
    change x = 0 at h
    cases h
    change attainable 0 tail
    induction tail with
    | nil => exact rfl
    | cons a l ih => exact Or.inl ih
  | cons a l ih =>
    cases h with
    | inl h => exact Or.inl (ih _ h)
    | inr h => exact Or.inr (ih _ h)

-- The other two new edges can take arbitrary values.
theorem cannotExtend (z : Nat) (hz : z ∈ ((List.range 64).drop 1)) :
    ∃ s, s ∈ choose 2 (List.range 7) ∧
      ∀ x y, undetected (z :: (columns H8 (s ++ [7]) ++ [x,y])) := by
  have hz' := allPass (fun w => (choose 2 (List.range 7)).any (loss w)) _ all63 z hz
  obtain ⟨s,hs,p⟩ := somePass (loss z) _ hz'
  exact ⟨s,hs,fun x y => Or.inl (addMore _ [x,y] _ (collision _ z p))⟩

end BinaryMBR
