axiom C : Type
axiom st : C → C → C
axiom op : C → C

infixl:65 " ⋆ " => st
postfix:max "ᵒ" => op

axiom assoc : ∀ a b c, a ⋆ (b ⋆ c) = (a ⋆ b) ⋆ c
axiom op_prop : ∀ a, a ⋆ aᵒ ⋆ a = a

noncomputable def co (x : C) : C := xᵒ ⋆ x ⋆ xᵒ
postfix:max "ᶜ" => co

theorem prop₁ : ∀ a, a ⋆ aᶜ ⋆ a = a :=
  by
    intro a
    rw [co, assoc, assoc, op_prop, op_prop]
theorem prop₂ : ∀ a, aᶜ ⋆ a ⋆ aᶜ = aᶜ :=
  by
    intro a
    rw [co, ← assoc aᵒ, ← assoc aᵒ, op_prop, assoc aᵒ a aᵒ, assoc, ← assoc aᵒ a, assoc a aᵒ a, op_prop]

axiom commute : ∀ a b, a ⋆ a = a → b ⋆ b = b → a ⋆ b = b ⋆ a

theorem uniqueness (p1 : a ⋆ z ⋆ a = a) (p2 : z ⋆ a ⋆ z = z) : z = aᶜ :=
  calc
    z = z ⋆ a ⋆ z := by rw [p2]
    _ = z ⋆ a ⋆ (aᶜ ⋆ a) ⋆ z :=
      by
        rw (occs := [1]) [← prop₁ a]
        rw [← assoc a aᶜ, assoc]
    _ = (aᶜ ⋆ a) ⋆ (z ⋆ a) ⋆ z :=
      by
        rw [commute (z ⋆ a)]
        · exact h1
        · exact h2
    _ = aᶜ ⋆ (a ⋆ z ⋆ a) ⋆ z := by rw [assoc, assoc, assoc]
    _ = aᶜ ⋆ a ⋆ z := by rw [p1]
    _ = (aᶜ ⋆ a ⋆ aᶜ) ⋆ a ⋆ z := by rw (occs := [1]) [← prop₂ a]
    _ = aᶜ ⋆ ((a ⋆ aᶜ) ⋆ (a ⋆ z)) := by rw [assoc, assoc, assoc]
    _ = aᶜ ⋆ ((a ⋆ z) ⋆ (a ⋆ aᶜ)) :=
      by
        rw [commute (a ⋆ z)]
        · exact h3
        · exact h4
    _ = aᶜ ⋆ (a ⋆ z ⋆ a) ⋆ aᶜ := by rw [assoc, assoc, ← assoc aᶜ]
    _ = aᶜ ⋆ a ⋆ aᶜ := by rw [p1]
    _ = aᶜ := by rw [prop₂]
  where
    h1 : z ⋆ a ⋆ (z ⋆ a) = z ⋆ a := by rw [assoc, p2]
    h2 : aᶜ ⋆ a ⋆ (aᶜ ⋆ a) = aᶜ ⋆ a := by rw [assoc, prop₂]
    h3 : a ⋆ z ⋆ (a ⋆ z) = a ⋆ z := by rw [assoc, p1]
    h4 : a ⋆ aᶜ ⋆ (a ⋆ aᶜ) = a ⋆ aᶜ := by rw [assoc, prop₁]
