-- P02 : avant-dernier élément

inductive LastButOne {α : Type} (x : α) : List α → Prop where
  | base (y : α) : LastButOne x [x, y]
  | step (y z : α) (l : List α) : LastButOne x (z :: l) → LastButOne x (y :: z :: l)

example : LastButOne 'c' ['a', 'b', 'c', 'd'] :=
  .step 'a' 'b' _ (.step 'b' 'c' _ (.base 'd'))

theorem lastButOne_nil {α : Type} (x : α) : ¬ LastButOne x [] := by
  intro h
  cases h

theorem lastButOne_single {α : Type} (x y : α) : ¬ LastButOne x [y] := by
  intro h
  cases h

theorem lastButOne_mem {α : Type} {x : α} {l : List α} (h : LastButOne x l) : x ∈ l := by
  induction h with
  | base y => exact List.Mem.head _
  | step y z l _ ih => exact List.Mem.tail y ih

theorem lastButOne_unique {α : Type} {x w : α} {l : List α}
    (h₁ : LastButOne x l) (h₂ : LastButOne w l) : x = w := by
  induction h₁ generalizing w with
  | base y =>
    cases h₂ with
    | base => rfl
    | step _ _ _ h => exact absurd h (lastButOne_single w y)
  | step y z l hx ih =>
    cases h₂ with
    | base => exact absurd hx (lastButOne_single x z)
    | step _ _ _ h => exact ih h

theorem lastButOne_exists {α : Type} (a b : α) (t : List α) :
    ∃ x, LastButOne x (a :: b :: t) := by
  induction t generalizing a b with
  | nil => exact ⟨a, LastButOne.base b⟩
  | cons c u ih =>
    obtain ⟨x, hx⟩ := ih b c
    exact ⟨x, LastButOne.step a b (c :: u) hx⟩

theorem lastButOne_iff_append {α : Type} (x : α) (l : List α) :
    LastButOne x l ↔ ∃ l1 y, l = l1 ++ [x, y] := by
  constructor
  · intro h
    induction h with
    | base y => exact ⟨[], y, rfl⟩
    | step y z l _ ih =>
      obtain ⟨l1, v, hl⟩ := ih
      exact ⟨y :: l1, v, by simp [hl]⟩
  · rintro ⟨l1, v, rfl⟩
    induction l1 with
    | nil => exact LastButOne.base v
    | cons y t ih =>
      cases t with
      | nil => exact LastButOne.step y x [v] (LastButOne.base v)
      | cons z u => exact LastButOne.step y z (u ++ [x, v]) ih
