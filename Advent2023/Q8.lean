import Mathlib.Data.Vector.Basic
import Mathlib.Data.Vector.Defs

inductive CompressedString : Nat → Type where
| empty : CompressedString 0
| one   : Bool → (n : Nat) → CompressedString (Nat.succ n)
| cons  : (n : Nat) → CompressedString (Nat.succ m) → CompressedString (Nat.succ (Nat.succ (m + n)))

def head_c : CompressedString (Nat.succ n) → Bool
| .one x n => x
| .cons _ str => not (head_c str)


def tail_c : CompressedString (Nat.succ n) → CompressedString n
| .one x c => match c with
              | .zero => .empty
              | .succ n => .one x n
| .cons c str => match c with
                 | .zero => str
                 | .succ n => .cons n str


def cons_c : Bool → CompressedString  n → CompressedString (Nat.succ n)
| b, .empty => .one b 0
| b, .one x n => if b = x
               then .one x (Nat.succ n)
               else .cons 0 (.one x n)
| b, .cons n str => if b = head_c (.cons n str)
                  then .cons (Nat.succ n) str
                  else .cons 0 (.cons n str)


@[simp]
def compress : {n : Nat} → List.Vector Bool n → CompressedString n
| .zero , _ => .empty
| .succ _ , v => cons_c (List.Vector.head v) (compress (List.Vector.tail v))

@[simp]
def decompress : ∀{n}, CompressedString n → List.Vector Bool n
| .zero, .empty => .nil
| .succ _, str => head_c str ::ᵥ decompress (tail_c str)

theorem prf₁ : ∀{n} (xs : CompressedString n), compress (decompress xs) = xs :=
  by
    intro _ xs
    induction xs with
    | empty => simp
    | one _ m =>
      induction m with
      | zero => simp [cons_c, head_c, tail_c]
      | succ _ ih =>
        rw [decompress, head_c, tail_c, compress]
        rw [List.Vector.head_cons, List.Vector.tail_cons, ih]
        simp [cons_c]
    | cons m xss ih =>
      induction m with
      | zero =>
        rw [decompress, head_c, tail_c, compress]
        rw [List.Vector.head_cons, List.Vector.tail_cons, ih]
        cases xss with
        | one b =>
          rw [head_c, cons_c]
          simp
        | cons _ xsss =>
          rw [head_c, Bool.not_not, cons_c]
          simp [head_c]
      | succ _ ih_k =>
        rw [decompress, head_c, tail_c, compress]
        rw [List.Vector.head_cons, List.Vector.tail_cons, ih_k]
        rw [cons_c, head_c]
        simp

theorem head_c_cons_c : head_c (cons_c x xs) = x :=
  by
    cases xs with
    | empty => rw [cons_c, head_c]
    | one b =>
      rw [cons_c]
      by_cases h : x = b
      · simp [h]
        rw [head_c]
      · simp [h, head_c]
        symm
        rwa [Bool.not_eq]
    | cons _ xss =>
      rw [cons_c, head_c]
      by_cases h : x = !head_c xss
      · simp [h, head_c]
      · simp at h
        simp [h, head_c]

theorem tail_c_cons_c : tail_c (cons_c x xs) = xs :=
  by
    cases xs with
    | empty => simp [cons_c, tail_c]
    | one b n =>
      rw [cons_c]
      by_cases h : x = b
      · simp [h, tail_c]
      · simp [h]
        cases n <;> rw [tail_c]
    | cons n xss =>
      rw [cons_c, head_c]
      by_cases h : x = !head_c xss
      · simp [h]
        cases n <;> rw [tail_c]
      · simp at h
        simp [h]
        cases n <;> rw [tail_c]

theorem prf₂ : ∀{n} (xs : List.Vector Bool n), decompress (compress xs) = xs :=
  by
    intro n xs
    induction xs with
    | nil => simp
    | cons ih =>
      rw [compress, List.Vector.head_cons, List.Vector.tail_cons, decompress, List.Vector.eq_cons_iff]
      rw [List.Vector.head_cons, List.Vector.tail_cons]
      apply And.intro
      · rw [head_c_cons_c]
      · rwa [tail_c_cons_c]
