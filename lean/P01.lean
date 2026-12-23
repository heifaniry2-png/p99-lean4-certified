-- P01 : dernier élément

inductive MyLast {α : Type} (x : α) : List α → Prop where
  | base : MyLast x [x]
  | step (y : α) (l : List α) : MyLast x l → MyLast x (y :: l)

example : MyLast 'd' ['a', 'b', 'c', 'd'] :=
  .step 'a' _ (.step 'b' _ (.step 'c' _ .base))

theorem myLast_nil {α : Type} (x : α) : ¬ MyLast x [] := by
  intro h
  cases h

theorem myLast_mem {α : Type} {x : α} {l : List α} (h : MyLast x l) : x ∈ l := by
  induction h with
  | base => exact List.Mem.head []
  | step y l _ ih => exact List.Mem.tail y ih

theorem myLast_unique {α : Type} {x z : α} {l : List α}
    (h₁ : MyLast x l) (h₂ : MyLast z l) : x = z := by
  induction h₁ generalizing z with
  | base =>
    cases h₂ with
    | base => rfl
    | step _ _ h => exact absurd h (myLast_nil z)
  | step y l hx ih =>
    cases h₂ with
    | base => exact absurd hx (myLast_nil x)
    | step _ _ h => exact ih h

theorem myLast_exists {α : Type} (l : List α) (hne : l ≠ []) : ∃ x, MyLast x l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons y t ih =>
    cases t with
    | nil => exact ⟨y, MyLast.base⟩
    | cons z u =>
      obtain ⟨x, hx⟩ := ih (List.cons_ne_nil z u)
      exact ⟨x, MyLast.step y (z :: u) hx⟩

theorem myLast_iff_append {α : Type} (x : α) (l : List α) :
    MyLast x l ↔ ∃ l1, l = l1 ++ [x] := by
  constructor
  · intro h
    induction h with
    | base => exact ⟨[], rfl⟩
    | step y l _ ih =>
      obtain ⟨l1, rfl⟩ := ih
      exact ⟨y :: l1, rfl⟩
  · rintro ⟨l1, rfl⟩
    induction l1 with
    | nil => exact MyLast.base
    | cons y t ih => exact MyLast.step y (t ++ [x]) ih
