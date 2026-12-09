inductive B : Type
| T : B
| F : B

def iterate : Nat → (B → B) → B → B
  | 0 , _, b => b
  | Nat.succ n , f, b => f (iterate n f b)

def twice : (B → B) → B → B := iterate 2

theorem goal : ∀ (f : B → B) (b : B) (n : Nat), iterate n (twice f) (f b) = f b :=
  by
    intro f b n
    induction n with
    | zero => simp [iterate]
    | succ k ih =>
      rw [iterate, ih]
      simp [twice, iterate]
      cases b with
      | T =>
        by_cases h : f B.T = B.T
        · simp [h]
        · simp [helper h]
          by_cases h' : f B.F = B.T
          · simp [h', helper h]
          · simp [helper h']
      | F =>
        by_cases h : f B.T = B.T
        · by_cases h' : f B.F = B.T
          · simp [h, h']
          · simp [helper h']
        · by_cases h' : f B.F = B.T
          · simp [h', helper h]
          · simp [helper h']
  where
    helper {b : B} : ¬b = B.T → b = B.F :=
      by
        intro h
        cases b with
        | T =>
          simp
          apply h
          rfl
        | F =>
          rfl
