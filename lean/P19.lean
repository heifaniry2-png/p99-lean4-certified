-- P19 : rotation de n places vers la gauche

-- Repris de P17 (nécessaire pour que ce fichier soit indépendant)

inductive SplitAt {α : Type} : Nat → List α → List α → List α → Prop where
  | zero (l : List α) : SplitAt 0 l [] l
  | succ (n : Nat) (x : α) (l l₁ l₂ : List α) :
      SplitAt n l l₁ l₂ → SplitAt (n + 1) (x :: l) (x :: l₁) l₂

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

-- P19

inductive Rotate {α : Type} (n : Nat) (l r : List α) : Prop where
  | mk (a b : List α) : SplitAt n l a b → r = b ++ a → Rotate n l r

example : Rotate 3 ['a', 'b', 'c', 'd', 'e'] ['d', 'e', 'a', 'b', 'c'] :=
  .mk ['a', 'b', 'c'] ['d', 'e']
    (.succ 2 'a' _ _ _ (.succ 1 'b' _ _ _ (.succ 0 'c' _ _ _ (.zero _)))) rfl

theorem rotate_exists {α : Type} (n : Nat) (l : List α) (h : n ≤ l.length) :
    ∃ r, Rotate n l r := by
  obtain ⟨a, b, hs⟩ := splitAt_exists n l h
  exact ⟨b ++ a, .mk a b hs rfl⟩

theorem rotate_unique {α : Type} {n : Nat} {l r₁ r₂ : List α}
    (h₁ : Rotate n l r₁) (h₂ : Rotate n l r₂) : r₁ = r₂ := by
  cases h₁ with
  | mk a b hs he =>
    cases h₂ with
    | mk a' b' hs' he' =>
      obtain ⟨e1, e2⟩ := splitAt_unique hs hs'
      subst e1
      subst e2
      rw [he, he']

theorem rotate_length {α : Type} {n : Nat} {l r : List α} (h : Rotate n l r) :
    r.length = l.length := by
  cases h with
  | mk a b hs he =>
    obtain ⟨e, _⟩ := splitAt_correct hs
    subst he
    subst e
    rw [List.length_append, List.length_append, Nat.add_comm]

theorem rotate_mem {α : Type} {n : Nat} {l r : List α} (h : Rotate n l r) (z : α) :
    z ∈ r ↔ z ∈ l := by
  cases h with
  | mk a b hs he =>
    obtain ⟨e, _⟩ := splitAt_correct hs
    subst he
    subst e
    simp [or_comm]

theorem rotate_zero {α : Type} (l : List α) : Rotate 0 l l :=
  .mk [] l (.zero l) (by simp)
