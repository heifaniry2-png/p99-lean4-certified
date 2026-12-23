-- P15 : répéter chaque élément n fois

inductive Repli {α : Type} (n : Nat) : List α → List α → Prop where
  | nil : Repli n [] []
  | cons (x : α) (l r : List α) : Repli n l r → Repli n (x :: l) (List.replicate n x ++ r)

example : Repli 3 ['a', 'b'] ['a', 'a', 'a', 'b', 'b', 'b'] :=
  .cons 'a' ['b'] ['b', 'b', 'b'] (.cons 'b' [] [] .nil)

theorem repli_exists {α : Type} (n : Nat) (l : List α) : ∃ r, Repli n l r := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons x t ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨List.replicate n x ++ r, .cons x t r hr⟩

theorem repli_unique {α : Type} {n : Nat} {l r₁ r₂ : List α}
    (h₁ : Repli n l r₁) (h₂ : Repli n l r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | nil => cases h₂; rfl
  | cons x l r _ ih =>
    cases h₂ with
    | cons _ _ r' h' => rw [ih h']

theorem repli_length {α : Type} {n : Nat} {l r : List α} (h : Repli n l r) :
    r.length = n * l.length := by
  induction h with
  | nil => simp
  | cons x l r _ ih =>
    rw [List.length_append, List.length_replicate, ih, List.length_cons,
      Nat.mul_add, Nat.mul_one, Nat.add_comm]
