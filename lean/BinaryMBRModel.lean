namespace BinaryMBR
set_option autoImplicit false

def sumBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, a, b => (a+b)%2 + 2*sumBits k (a/2) (b/2)

def atCol : List Nat → Nat → Nat
  | [], _ => 0
  | h :: _, 0 => h
  | _ :: t, j+1 => atCol t j

-- Columns and syndromes are little-endian binary vectors in Nat.
def avoids (x : Nat) : List Nat → Bool
  | [] => !(x == 0)
  | h :: t => avoids x t && avoids (sumBits 6 x h) t

def free : List Nat → Bool
  | [] => true
  | h :: t => avoids h t && free t

def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x :: tail => (choose k tail).map (x :: ·) ++ choose (k+1) tail

def columns (H : Nat → Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => xs.map (H x) ++ columns H xs

def tests (H : Nat → Nat → Nat) (c : Nat) (V : List Nat) : Bool :=
  (choose c V).all fun v => free (columns H v)

-- A choice of a subset of the erased positions has the given syndrome.
def attainable (x : Nat) : List Nat → Prop
  | [] => x = 0
  | h :: t => attainable x t ∨ attainable (sumBits 6 x h) t

-- A nonempty difference of words, supported on the erased edges, with syndrome zero.
def undetected : List Nat → Prop
  | [] => False
  | h :: t => attainable h t ∨ undetected t

def corrects (H : Nat → Nat → Nat) (c : Nat) (V : List Nat) : Prop :=
  ∀ s, s ∈ choose c V → ¬ undetected (columns H s)

def nodeBit (f : Nat → Nat → Bool) (i j : Nat) : Bool :=
  if i < j then f i j else f j i

def transfer (i j : Nat) (f : Nat → Nat → Bool) := nodeBit f j i

end BinaryMBR
