-- P05 : inverser une liste

inductive MyReverse {α : Type} : List α → List α → Prop where
  | nil : MyReverse [] []
  | cons (x : α) (l r : List α) : MyReverse l r → MyReverse (x :: l) (r ++ [x])

example : MyReverse ['a', 'b', 'c'] ['c', 'b', 'a'] :=
  .cons 'a' ['b', 'c'] ['c', 'b'] (.cons 'b' ['c'] ['c'] (.cons 'c' [] [] .nil))

theorem myReverse_correct {α : Type} {l r : List α}
    (h : MyReverse l r) : r = l.reverse := by
  induction h with
  | nil => rfl
  | cons x l r _ ih => subst ih; simp

theorem myReverse_complete {α : Type} (l : List α) : MyReverse l l.reverse := by
  induction l with
  | nil => exact MyReverse.nil
  | cons x t ih =>
    rw [List.reverse_cons]
    exact MyReverse.cons x t t.reverse ih

theorem myReverse_unique {α : Type} {l r₁ r₂ : List α}
    (h₁ : MyReverse l r₁) (h₂ : MyReverse l r₂) : r₁ = r₂ :=
  (myReverse_correct h₁).trans (myReverse_correct h₂).symm

theorem myReverse_iff {α : Type} (l r : List α) :
    MyReverse l r ↔ l.reverse = r := by
  constructor
  · intro h
    exact (myReverse_correct h).symm
  · rintro rfl
    exact myReverse_complete l

theorem myReverse_length {α : Type} {l r : List α}
    (h : MyReverse l r) : r.length = l.length := by
  induction h with
  | nil => rfl
  | cons x l r _ ih => simp [ih]

theorem myReverse_symm {α : Type} {l r : List α}
    (h : MyReverse l r) : MyReverse r l := by
  have hr := myReverse_correct h
  subst hr
  have h2 := myReverse_complete l.reverse
  rw [List.reverse_reverse] at h2
  exact h2
