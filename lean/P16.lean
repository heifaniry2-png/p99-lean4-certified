-- P16 : supprimer un élément sur n

inductive DropEvery {α : Type} (n : Nat) : Nat → List α → List α → Prop where
  | nil (k : Nat) : DropEvery n k [] []
  | drop (x : α) (l r : List α) : DropEvery n n l r → DropEvery n 1 (x :: l) r
  | keep (x : α) (l r : List α) (k : Nat) :
      DropEvery n (k + 1) l r → DropEvery n (k + 2) (x :: l) (x :: r)

example : DropEvery 2 2 ['a', 'b', 'c', 'd'] ['a', 'c'] :=
  .keep 'a' _ _ 0 (.drop 'b' _ _ (.keep 'c' _ _ 0 (.drop 'd' _ _ (.nil 2))))

theorem dropEvery_sublist {α : Type} {n k : Nat} {l r : List α}
    (h : DropEvery n k l r) : List.Sublist r l := by
  induction h with
  | nil k => exact List.Sublist.slnil
  | drop x l r _ ih => exact List.Sublist.cons x ih
  | keep x l r k _ ih => exact List.Sublist.cons_cons x ih

theorem dropEvery_exists {α : Type} {n : Nat} (hn : 1 ≤ n) (l : List α) (k : Nat)
    (hk : 1 ≤ k) : ∃ r, DropEvery n k l r := by
  induction l generalizing k with
  | nil => exact ⟨[], .nil k⟩
  | cons x t ih =>
    cases k with
    | zero => exact absurd hk (by decide)
    | succ m =>
      cases m with
      | zero =>
        obtain ⟨r, hr⟩ := ih n hn
        exact ⟨r, .drop x t r hr⟩
      | succ j =>
        obtain ⟨r, hr⟩ := ih (j + 1) (by omega)
        exact ⟨x :: r, .keep x t r j hr⟩

theorem dropEvery_unique {α : Type} {n k : Nat} {l r₁ r₂ : List α}
    (h₁ : DropEvery n k l r₁) (h₂ : DropEvery n k l r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | nil k => cases h₂; rfl
  | drop x l r _ ih =>
    cases h₂ with
    | drop _ _ _ h' => exact ih h'
  | keep x l r k _ ih =>
    cases h₂ with
    | keep _ _ _ _ h' => rw [ih h']
