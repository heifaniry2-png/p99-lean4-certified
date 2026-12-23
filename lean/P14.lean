-- P14 : dupliquer chaque élément

inductive Dupli {α : Type} : List α → List α → Prop where
  | nil : Dupli [] []
  | cons (x : α) (l r : List α) : Dupli l r → Dupli (x :: l) (x :: x :: r)

example : Dupli ['a', 'b', 'c'] ['a', 'a', 'b', 'b', 'c', 'c'] :=
  .cons 'a' _ _ (.cons 'b' _ _ (.cons 'c' _ _ .nil))

theorem dupli_exists {α : Type} (l : List α) : ∃ r, Dupli l r := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons x t ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨x :: x :: r, .cons x t r hr⟩

theorem dupli_unique {α : Type} {l r₁ r₂ : List α}
    (h₁ : Dupli l r₁) (h₂ : Dupli l r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | nil => cases h₂; rfl
  | cons x l r _ ih =>
    cases h₂ with
    | cons _ _ r' h' => rw [ih h']

theorem dupli_length {α : Type} {l r : List α} (h : Dupli l r) :
    r.length = 2 * l.length := by
  induction h with
  | nil => rfl
  | cons x l r _ ih => simp only [List.length_cons]; omega
