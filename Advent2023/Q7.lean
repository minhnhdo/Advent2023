axiom T : Type
axiom f : T → T

-- marked noncomputable as f may be noncomputable
@[simp]
noncomputable def tortoise (p : T × T) : T × T := (f p.1, p.2)
@[simp]
noncomputable def hare (p : T × T) : T × T := (p.1, f p.2)

inductive Run : T × T → (length : Nat) → Prop where
| empty : Run (c , c) 0
| step  : Run (tortoise p) n → Run p (Nat.succ n)

@[simp]
def Loop (n : Nat) : Prop := ∃ c : T, Run (c , c) n

noncomputable def race (p : T × T) : T × T := hare (hare (tortoise p))

theorem invariant : Run p n → Run (race p) n.succ :=
  by
    intro h
    induction h with
    | empty =>
      apply Run.step
      apply Run.empty
    | step h' ih =>
      apply Run.step
      assumption

theorem helper : Run p n → Run (Nat.repeat race m p) (n + m) :=
  by
    intro h
    induction m with
    | zero =>
      simp [Nat.repeat]
      assumption
    | succ =>
      simp [Nat.repeat]
      rw [← Nat.add_assoc]
      apply invariant
      assumption

theorem goal : Nat.repeat race n (x , x) = (c, c) → Loop n :=
  by
    intro h
    apply Exists.intro c
    rw [← h]
    rw (occs := [2]) [← Nat.zero_add n]
    apply helper
    apply Run.empty
