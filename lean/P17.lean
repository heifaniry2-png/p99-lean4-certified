-- P17 : couper une liste en deux

inductive SplitAt {α : Type} : Nat → List α → List α → List α → Prop where
  | zero (l : List α) : SplitAt 0 l [] l
  | succ (n : Nat) (x : α) (l l₁ l₂ : List α) :
      SplitAt n l l₁ l₂ → SplitAt (n + 1) (x :: l) (x :: l₁) l₂

example : SplitAt 3 ['a', 'b', 'c', 'd', 'e'] ['a', 'b', 'c'] ['d', 'e'] :=
  .succ 2 'a' _ _ _ (.succ 1 'b' _ _ _ (.succ 0 'c' _ _ _ (.zero _)))

theorem splitAt_correct {α : Type} {n : Nat} {l l₁ l₂ : List α}
    (h : SplitAt n l l₁ l₂) : l = l₁ ++ l₂ ∧ l₁.length = n := by
  induction h with
  | zero l => exact ⟨rfl, rfl⟩
  | succ n x l l₁ l₂ _ ih =>
    obtain ⟨h1, h2⟩ := ih
    subst h1
    exact ⟨rfl, by simp [h2]⟩

theorem splitAt_exists {α : Type} (n : Nat) (l : List α) (h : n ≤ l.length) :
    ∃ l₁ l₂, SplitAt n l l₁ l₂ := by
  induction n generalizing l with
  | zero => exact ⟨[], l, .zero l⟩
  | succ n ih =>
    cases l with
    | nil => simp at h
    | cons x t =>
      obtain ⟨l₁, l₂, hs⟩ := ih t (by simp at h; omega)
      exact ⟨x :: l₁, l₂, .succ n x t l₁ l₂ hs⟩

theorem splitAt_unique {α : Type} {n : Nat} {l a b c d : List α}
    (h₁ : SplitAt n l a b) (h₂ : SplitAt n l c d) : a = c ∧ b = d := by
  induction h₁ generalizing c d with
  | zero l => cases h₂; exact ⟨rfl, rfl⟩
  | succ n x l l₁ l₂ _ ih =>
    cases h₂ with
    | succ _ _ _ c' d' h' =>
      obtain ⟨e1, e2⟩ := ih h'
      subst e1
      subst e2
      exact ⟨rfl, rfl⟩
