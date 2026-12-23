-- P07 : aplatir une liste imbriquée

inductive Nested (α : Type) where
  | atom : α → Nested α
  | nil : Nested α
  | cons : Nested α → Nested α → Nested α

inductive Flatten {α : Type} : Nested α → List α → Prop where
  | atom (x : α) : Flatten (.atom x) [x]
  | nil : Flatten .nil []
  | cons (a b : Nested α) (l₁ l₂ : List α) :
      Flatten a l₁ → Flatten b l₂ → Flatten (.cons a b) (l₁ ++ l₂)

example : Flatten (Nested.cons (.atom 'a')
    (.cons (.cons (.atom 'b') (.cons (.atom 'c') .nil)) .nil)) ['a', 'b', 'c'] := by
  have h := Flatten.cons _ _ _ _ (Flatten.atom 'a')
    (Flatten.cons _ _ _ _
      (Flatten.cons _ _ _ _ (Flatten.atom 'b') (Flatten.cons _ _ _ _ (Flatten.atom 'c') Flatten.nil))
      Flatten.nil)
  exact h

theorem flatten_exists {α : Type} (n : Nested α) : ∃ l, Flatten n l := by
  induction n with
  | atom x => exact ⟨[x], .atom x⟩
  | nil => exact ⟨[], .nil⟩
  | cons a b iha ihb =>
    obtain ⟨l₁, h₁⟩ := iha
    obtain ⟨l₂, h₂⟩ := ihb
    exact ⟨l₁ ++ l₂, .cons a b l₁ l₂ h₁ h₂⟩

theorem flatten_unique {α : Type} {n : Nested α} {l₁ l₂ : List α}
    (h₁ : Flatten n l₁) (h₂ : Flatten n l₂) : l₁ = l₂ := by
  induction h₁ generalizing l₂ with
  | atom x => cases h₂; rfl
  | nil => cases h₂; rfl
  | cons a b la lb _ _ iha ihb =>
    cases h₂ with
    | cons _ _ ma mb hma hmb => rw [iha hma, ihb hmb]
