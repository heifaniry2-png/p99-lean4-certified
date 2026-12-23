-- P20 : retirer le K-ième élément

-- Repris de P03 (nécessaire pour que ce fichier soit indépendant)

inductive ElementAt {α : Type} (x : α) : List α → Nat → Prop where
  | base (l : List α) : ElementAt x (x :: l) 1
  | step (y : α) (l : List α) (k : Nat) : ElementAt x l k → ElementAt x (y :: l) (k + 1)

-- P20

inductive RemoveAt {α : Type} : Nat → List α → α → List α → Prop where
  | base (x : α) (l : List α) : RemoveAt 1 (x :: l) x l
  | step (k : Nat) (y : α) (l : List α) (x : α) (r : List α) :
      RemoveAt k l x r → RemoveAt (k + 1) (y :: l) x (y :: r)

example : RemoveAt 2 ['a', 'b', 'c', 'd'] 'b' ['a', 'c', 'd'] :=
  .step 1 'a' _ 'b' _ (.base 'b' _)

theorem removeAt_zero {α : Type} (l : List α) (x : α) (r : List α) : ¬ RemoveAt 0 l x r := by
  intro h
  cases h

theorem removeAt_elementAt {α : Type} {k : Nat} {l r : List α} {x : α}
    (h : RemoveAt k l x r) : ElementAt x l k := by
  induction h with
  | base x l => exact ElementAt.base l
  | step k y l x r _ ih => exact ElementAt.step y l k ih

theorem removeAt_correct {α : Type} {k : Nat} {l r : List α} {x : α}
    (h : RemoveAt k l x r) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ a.length + 1 = k := by
  induction h with
  | base x l => exact ⟨[], l, rfl, rfl, rfl⟩
  | step k y l x r _ ih =>
    obtain ⟨a, b, rfl, rfl, rfl⟩ := ih
    exact ⟨y :: a, b, rfl, rfl, rfl⟩

theorem removeAt_length {α : Type} {k : Nat} {l r : List α} {x : α}
    (h : RemoveAt k l x r) : r.length + 1 = l.length := by
  induction h with
  | base x l => rfl
  | step k y l x r _ ih => simp only [List.length_cons]; omega

theorem removeAt_exists {α : Type} (l : List α) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ l.length) :
    ∃ x r, RemoveAt k l x r := by
  induction l generalizing k with
  | nil => simp at hk2; omega
  | cons y t ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero => exact ⟨y, t, .base y t⟩
      | succ j =>
        obtain ⟨x, r, h⟩ := ih (j + 1) (by omega) (by simp only [List.length_cons] at hk2; omega)
        exact ⟨x, y :: r, .step (j + 1) y t x r h⟩

theorem removeAt_unique {α : Type} {k : Nat} {l r₁ r₂ : List α} {x₁ x₂ : α}
    (h₁ : RemoveAt k l x₁ r₁) (h₂ : RemoveAt k l x₂ r₂) : x₁ = x₂ ∧ r₁ = r₂ := by
  induction h₁ generalizing x₂ r₂ with
  | base x l =>
    cases h₂ with
    | base => exact ⟨rfl, rfl⟩
    | step _ _ _ _ _ h => exact absurd h (removeAt_zero _ _ _)
  | step k y l x r hx ih =>
    cases h₂ with
    | base => exact absurd hx (removeAt_zero _ _ _)
    | step _ _ _ _ r' h' =>
      obtain ⟨e1, e2⟩ := ih h'
      subst e1
      subst e2
      exact ⟨rfl, rfl⟩
