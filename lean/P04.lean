-- P04 : nombre d éléments

inductive MyLength {α : Type} : List α → Nat → Prop where
  | nil : MyLength [] 0
  | cons (y : α) (l : List α) (n : Nat) : MyLength l n → MyLength (y :: l) (n + 1)

example : MyLength ['a', 'b', 'c'] 3 :=
  .cons 'a' _ 2 (.cons 'b' _ 1 (.cons 'c' _ 0 .nil))

theorem myLength_correct {α : Type} {l : List α} {n : Nat}
    (h : MyLength l n) : n = l.length := by
  induction h with
  | nil => rfl
  | cons y l n _ ih => subst ih; rfl

theorem myLength_complete {α : Type} (l : List α) : MyLength l l.length := by
  induction l with
  | nil => exact MyLength.nil
  | cons y t ih => exact MyLength.cons y t t.length ih

theorem myLength_unique {α : Type} {l : List α} {n m : Nat}
    (h₁ : MyLength l n) (h₂ : MyLength l m) : n = m :=
  (myLength_correct h₁).trans (myLength_correct h₂).symm

theorem myLength_iff {α : Type} (l : List α) (n : Nat) :
    MyLength l n ↔ l.length = n := by
  constructor
  · intro h
    exact (myLength_correct h).symm
  · rintro rfl
    exact myLength_complete l

theorem myLength_append {α : Type} {l1 l2 : List α} {n m : Nat}
    (h₁ : MyLength l1 n) (h₂ : MyLength l2 m) : MyLength (l1 ++ l2) (n + m) := by
  induction h₁ with
  | nil => simp only [List.nil_append, Nat.zero_add]; exact h₂
  | cons y l n _ ih =>
    rw [Nat.add_right_comm]
    exact MyLength.cons y (l ++ l2) (n + m) ih
