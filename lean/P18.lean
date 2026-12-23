-- P18 : extraire une tranche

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

-- P18

inductive Slice {α : Type} (i k : Nat) (l r : List α) : Prop where
  | mk (a b c : List α) :
      SplitAt (i - 1) l a b → SplitAt (k - i + 1) b r c → Slice i k l r

example : Slice 2 3 ['a', 'b', 'c', 'd'] ['b', 'c'] :=
  .mk ['a'] ['b', 'c', 'd'] ['d'] (.succ 0 'a' _ _ _ (.zero _))
    (.succ 1 'b' _ _ _ (.succ 0 'c' _ _ _ (.zero _)))

theorem slice_correct {α : Type} {i k : Nat} {l r : List α} (h : Slice i k l r) :
    r.length = k - i + 1 ∧ ∃ a c, l = a ++ r ++ c ∧ a.length = i - 1 := by
  cases h with
  | mk a b c h1 h2 =>
    obtain ⟨e1, l1⟩ := splitAt_correct h1
    obtain ⟨e2, l2⟩ := splitAt_correct h2
    refine ⟨l2, a, c, ?_, l1⟩
    rw [e1, e2, List.append_assoc]

theorem slice_unique {α : Type} {i k : Nat} {l r₁ r₂ : List α}
    (h₁ : Slice i k l r₁) (h₂ : Slice i k l r₂) : r₁ = r₂ := by
  cases h₁ with
  | mk a b c h1 h2 =>
    cases h₂ with
    | mk a' b' c' h1' h2' =>
      obtain ⟨_, eb⟩ := splitAt_unique h1 h1'
      subst eb
      exact (splitAt_unique h2 h2').1

theorem slice_exists {α : Type} {i k : Nat} (l : List α)
    (hi : 1 ≤ i) (hik : i ≤ k) (hk : k ≤ l.length) : ∃ r, Slice i k l r := by
  obtain ⟨a, b, h1⟩ := splitAt_exists (i - 1) l (by omega)
  obtain ⟨e1, l1⟩ := splitAt_correct h1
  have hb : b.length = l.length - (i - 1) := by
    rw [e1, List.length_append, l1]
    omega
  obtain ⟨r, c, h2⟩ := splitAt_exists (k - i + 1) b (by omega)
  exact ⟨r, .mk a b c h1 h2⟩
