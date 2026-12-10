inductive subseq {A : Type} : List A → List A → Prop where
| subseq_nil : subseq [] []
| subseq_cons : ∀{xs ys}{x}, subseq xs ys → subseq (x :: xs) (x :: ys)
| subseq_skip : ∀{x}{xs ys}, subseq xs ys → subseq xs (x :: ys)
infix:50 " ⊑ " => subseq

theorem subseq_refl : ∀{A : Type} (xs : List A), xs ⊑ xs :=
  by
    intro _ xs
    induction xs with
    | nil =>
      exact subseq.subseq_nil
    | cons =>
      apply subseq.subseq_cons
      assumption

theorem subseq_trans : ∀{A : Type}{xs ys zs : List A}, xs ⊑ ys → ys ⊑ zs → xs ⊑ zs :=
  by
    intro _ xs ys zs hxy hyz
    induction hyz generalizing xs with
    | subseq_nil =>
      assumption
    | subseq_cons hyz ih =>
      cases hxy with
      | subseq_cons hxy =>
        apply subseq.subseq_cons
        apply ih
        assumption
      | subseq_skip hyz =>
        apply subseq.subseq_skip
        apply ih
        assumption
    | subseq_skip hxy ih =>
      apply subseq.subseq_skip
      apply ih
      assumption

theorem subseq_of_cons_subseq {A: Type} {xs ys : List A} : ∀ (x : A), (x :: xs) ⊑ ys → xs ⊑ ys :=
  by
    intro _ h
    induction ys with
    | nil =>
      cases h
    | cons _ _ ih =>
      apply subseq.subseq_skip
      cases h with
      | subseq_cons =>
        assumption
      | subseq_skip =>
        apply ih
        assumption

theorem subseq_len : ∀{A : Type}{xs ys : List A}, xs ⊑ ys → List.length xs ≤ List.length ys :=
  by
    intro _ xs ys h
    induction xs generalizing ys with
    | nil =>
      simp
    | cons x xs ih =>
      cases h with
      | subseq_cons h' =>
        simp
        apply ih
        assumption
      | subseq_skip =>
        simp
        apply ih
        apply subseq_of_cons_subseq x
        assumption

theorem subseq_antisym : ∀{A : Type}{xs ys : List A}, xs ⊑ ys → ys ⊑ xs → xs = ys :=
  by
    intro _ xs ys hxy hyx
    induction hxy with
    | subseq_nil => rfl
    | subseq_cons hxy ih =>
      simp
      apply ih
      cases hyx with
      | subseq_cons =>
        assumption
      | subseq_skip =>
        apply subseq_of_cons_subseq
        assumption
    | subseq_skip hxy ih =>
      have h_len_xy := subseq_len hxy
      have h_len_yx := subseq_len hyx
      simp at h_len_yx
      have := Nat.not_le_of_lt (Nat.lt_of_succ_le h_len_yx)
      contradiction
