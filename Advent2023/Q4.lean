import Init.Data.Int.Lemmas

def Point : Type := Int × Int

def up : Point → Point
| ( x , y ) => (x , y + 1)
def down : Point → Point
| ( x , y ) => (x , y - 1)
def left : Point → Point
| ( x , y ) => (x - 1 , y)
def right : Point → Point
| ( x , y ) => (x + 1 , y)

inductive OrthoPath : Point → Point → Type where
| move_up    : OrthoPath (up p) q → OrthoPath p q
| move_down  : OrthoPath (down p) q → OrthoPath p q
| move_left  : OrthoPath (left p) q → OrthoPath p q
| move_right : OrthoPath (right p) q → OrthoPath p q
| stop       : OrthoPath p p

def path_length : OrthoPath p q → Nat
| .move_up p    => .succ (path_length p)
| .move_down p  => .succ (path_length p)
| .move_left p  => .succ (path_length p)
| .move_right p => .succ (path_length p)
| .stop => 0

def manhattan : Point → Point → Nat
| (x₁ , y₁), (x₂ , y₂) => Int.natAbs (x₂ - x₁) + Int.natAbs (y₂ - y₁)

theorem helper_succ : Int.natAbs (a - b) ≤ Nat.succ (Int.natAbs (a - (b + 1))) := by
  have proof := Int.natAbs_add_le (a - (b+1)) 1
  have h : a - (b+1) + 1 = a-b := by
    rw [ Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_assoc, Int.add_comm (-1) 1,
         ←Int.sub_eq_add_neg, Int.sub_self, Int.add_zero, ←Int.sub_eq_add_neg ]
  rw [h] at proof
  exact proof
theorem helper_pred : Int.natAbs (a - b) ≤ Nat.succ (Int.natAbs (a - (b - 1))) := by
  have proof := Int.natAbs_add_le (a - (b-1)) (-1)
  have h : a - (b-1) + -1 = a-b := by
    rw [ Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc,
         Int.add_assoc, ←Int.sub_eq_add_neg, Int.sub_self, Int.add_zero, ←Int.sub_eq_add_neg ]
  rw [h] at proof
  exact proof

-- the following theorems proved useful
-- Nat.add_succ Nat.succ_add Nat.add_le_add Nat.succ_le_succ

theorem Int.natAbs_sub_ge {a b : Int} : (a - b).natAbs ≥ a.natAbs - b.natAbs :=
  by
    simp
    rw (occs := [1]) [← Int.sub_add_cancel a b]
    apply Int.natAbs_add_le

theorem manhattan_up : manhattan p q ≤ (manhattan (up p) q).succ :=
  by
    cases p with | mk x₁ y₁
    cases q with | mk x₂ y₂
    simp [up, manhattan]
    rw [Nat.add_assoc, Nat.add_le_add_iff_left]
    have h := calc
      (y₂ - y₁).natAbs - (y₂ - (y₁ + 1)).natAbs ≤ ((y₂ - y₁) - (y₂ - (y₁ + 1))).natAbs := Int.natAbs_sub_ge
      _ = (1 + (y₂ - y₁) - (y₂ - y₁)).natAbs :=
        by
          rw [Int.sub_eq_add_neg (b := y₁ + 1), Int.neg_add, ← Int.add_assoc, Int.sub_eq_add_neg (a := y₂ - y₁)]
          rw [Int.neg_add, Int.neg_neg, ← Int.add_assoc, Int.add_right_comm, Int.add_comm (b := 1)]
          rfl
      _ = 1 :=
        by
          rw [Int.add_sub_cancel]
          simp
    simp at h
    rw [Nat.add_comm]
    exact h

theorem manhattan_down : manhattan p q ≤ (manhattan (down p) q).succ :=
  by
    cases p with | mk x₁ y₁
    cases q with | mk x₂ y₂
    simp [down, manhattan]
    rw [Nat.add_assoc, Nat.add_le_add_iff_left]
    have h := calc
      (y₂ - y₁).natAbs - (y₂ - (y₁ - 1)).natAbs ≤ ((y₂ - y₁) - (y₂ - (y₁ - 1))).natAbs := Int.natAbs_sub_ge
      _ = (-1 + (y₂ - y₁) - (y₂ - y₁)).natAbs :=
        by
          rw [Int.sub_eq_add_neg (b := y₁ - 1), Int.neg_sub, ← Int.add_sub_assoc, Int.sub_eq_add_neg (a := y₂ + 1)]
          rw [Int.add_right_comm, Int.add_neg_eq_sub, Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc]
          rw [Int.add_right_comm, Int.add_comm (b := -1)]
          rfl
      _ = 1 :=
        by
          rw [Int.add_sub_cancel]
          simp
    simp at h
    rw [Nat.add_comm]
    exact h

theorem manhattan_left : manhattan p q ≤ (manhattan (left p) q).succ :=
  by
    cases p with | mk x₁ y₁
    cases q with | mk x₂ y₂
    simp [left, manhattan]
    rw [Nat.add_right_comm, Nat.add_le_add_iff_right]
    have h := calc
      (x₂ - x₁).natAbs - (x₂ - (x₁ - 1)).natAbs ≤ ((x₂ - x₁) - (x₂ - (x₁ - 1))).natAbs := Int.natAbs_sub_ge
      _ = (-1 + (x₂ - x₁) - (x₂ - x₁)).natAbs :=
        by
          rw [Int.sub_eq_add_neg (b := x₁ - 1), Int.neg_sub, ← Int.add_sub_assoc, Int.sub_eq_add_neg (a := x₂ + 1)]
          rw [Int.add_right_comm, Int.add_neg_eq_sub, Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc]
          rw [Int.add_right_comm, Int.add_comm (b := -1)]
          rfl
      _ = 1 :=
        by
          rw [Int.add_sub_cancel]
          simp
    simp at h
    rw [Nat.add_comm]
    exact h

theorem manhattan_right : manhattan p q ≤ (manhattan (right p) q).succ :=
  by
    cases p with | mk x₁ y₁
    cases q with | mk x₂ y₂
    simp [right, manhattan]
    rw [Nat.add_right_comm, Nat.add_le_add_iff_right]
    have h := calc
      (x₂ - x₁).natAbs - (x₂ - (x₁ + 1)).natAbs ≤ ((x₂ - x₁) - (x₂ - (x₁ + 1))).natAbs := Int.natAbs_sub_ge
      _ = (1 + (x₂ - x₁) - (x₂ - x₁)).natAbs :=
        by
          rw [Int.sub_eq_add_neg (b := x₁ + 1), Int.neg_add, ← Int.add_assoc, Int.sub_eq_add_neg (a := x₂ - x₁)]
          rw [Int.neg_add, Int.neg_neg, ← Int.add_assoc, Int.add_right_comm, Int.add_comm (b := 1)]
          rfl
      _ = 1 :=
        by
          rw [Int.add_sub_cancel]
          simp
    simp at h
    rw [Nat.add_comm]
    exact h

theorem goal : ∀(path : OrthoPath p q), manhattan p q ≤ path_length path :=
  by
    intro path
    induction path with
    | @move_up p q path ih =>
      calc
        manhattan p q ≤ manhattan (up p) q + 1 := manhattan_up
        _ ≤ path_length path + 1 := Nat.add_le_add_right ih 1
    | @move_down p q path ih =>
      calc
        manhattan p q ≤ manhattan (down p) q + 1 := manhattan_down
        _ ≤ path_length path + 1 := Nat.add_le_add_right ih 1
    | @move_left p q path ih =>
      calc
        manhattan p q ≤ manhattan (left p) q + 1 := manhattan_left
        _ ≤ path_length path + 1 := Nat.add_le_add_right ih 1
    | @move_right p q path ih =>
      calc
        manhattan p q ≤ manhattan (right p) q + 1 := manhattan_right
        _ ≤ path_length path + 1 := Nat.add_le_add_right ih 1
    | @stop p =>
      cases p with | mk x₁ y₁
      simp [manhattan]
