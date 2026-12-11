inductive Symbol : Type where
| O : Symbol
| C : Symbol

inductive M : List Symbol → Type where
| empty : M []
| juxt  : M a → M b → M (a ++ b)
| nest  : M a → M (Symbol.O :: a ++ [ Symbol.C ])

inductive ListOf (P : List Symbol → Type) : List Symbol → Type where
| empty : ListOf P []
| cons  : P a → ListOf P b → ListOf P (a ++ b)

inductive N : List Symbol → Type where
| nest : ListOf N a → N (Symbol.O :: a ++ [ Symbol.C ])

def L := ListOf N

def helper {a b} : L a → L b → L (a ++ b) :=
  fun hLa hLb =>
    match hLa with
    | .empty =>
      by
        rw [List.nil_append]
        exact hLb
    | .cons hNc hL =>
      by
        rw [List.append_assoc]
        exact ListOf.cons hNc (helper hL hLb)

def goal : M s → L s :=
  fun hM =>
    match hM with
    | .empty => ListOf.empty
    | .juxt hMa hMb =>
      helper (goal hMa) (goal hMb)
    | @M.nest a hMa =>
      by
        rw [← List.append_nil (Symbol.O :: a ++ [Symbol.C])]
        exact ListOf.cons (N.nest (goal hMa)) ListOf.empty

-- Lean's support for mutual induction is terrible!
-- Serious bonus points for anyone who can prove this one:

@[simp] theorem List.sizeOf_append {A : Type} [SizeOf A] {a b : List A} : 1 + sizeOf (a ++ b) = sizeOf a + sizeOf b :=
  by
    induction a with
    | nil => simp
    | cons h t ih =>
      simp
      rw [Nat.add_comm (m := sizeOf h), Nat.add_assoc, ih, ← Nat.add_assoc, ← Nat.add_assoc]
      rw [Nat.add_comm (m := sizeOf h)]

def goal_reverse : L s → M s :=
  fun hL =>
    match hL with
    | .empty => M.empty
    | @ListOf.cons _ _ b hNa hLb =>
      match hNa with
      | @N.nest a hLa =>
        M.juxt (M.nest (goal_reverse hLa)) (goal_reverse hLb)
  decreasing_by
    · simp_wf
      show sizeOf a < 1 + 1 + sizeOf (a ++ Symbol.C :: b)
      rw [Nat.add_assoc, List.sizeOf_append]
      simp
      rw [Nat.add_comm, Nat.add_assoc]
      simp
    · simp_wf
      show sizeOf b < 1 + 1 + sizeOf (a ++ Symbol.C :: b)
      rw [Nat.add_assoc, List.sizeOf_append]
      simp
      repeat' rw [← Nat.add_assoc]
      rw [Nat.add_comm]
      simp
