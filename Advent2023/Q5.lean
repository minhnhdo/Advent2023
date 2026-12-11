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
    | @ListOf.cons _ c d hNc hL =>
      by
        rw [List.append_assoc]
        exact ListOf.cons hNc (helper hL hLb)

def goal : M s → L s :=
  fun hM =>
    match hM with
    | .empty =>
      ListOf.empty
    | .juxt hMa hMb =>
      helper (goal hMa) (goal hMb)
    | @M.nest a hMa =>
      by
        rw [← List.append_nil (Symbol.O :: a ++ [Symbol.C])]
        exact ListOf.cons (N.nest (goal hMa)) ListOf.empty

-- Lean's support for mutual induction is terrible!
-- Serious bonus points for anyone who can prove this one:
-- theorem goal : L s → M s := by sorry
