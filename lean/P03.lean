-- P03 : K-ième élément

inductive ElementAt {α : Type} (x : α) : List α → Nat → Prop where
  | base (l : List α) : ElementAt x (x :: l) 1
  | step (y : α) (l : List α) (k : Nat) : ElementAt x l k → ElementAt x (y :: l) (k + 1)

example : ElementAt 'c' ['a', 'b', 'c', 'd', 'e'] 3 :=
  .step 'a' _ 2 (.step 'b' _ 1 (.base _))

theorem elementAt_zero {α : Type} (x : α) (l : List α) : ¬ ElementAt x l 0 := by
  intro h
  cases h

theorem elementAt_bounds {α : Type} {x : α} {l : List α} {k : Nat}
    (h : ElementAt x l k) : 1 ≤ k ∧ k ≤ l.length := by
  induction h with
  | base l => simp only [List.length_cons]; omega
  | step y l k _ ih => simp only [List.length_cons]; omega

theorem elementAt_mem {α : Type} {x : α} {l : List α} {k : Nat}
    (h : ElementAt x l k) : x ∈ l := by
  induction h with
  | base l => exact List.Mem.head l
  | step y l k _ ih => exact List.Mem.tail y ih

theorem elementAt_unique {α : Type} {x z : α} {l : List α} {k : Nat}
    (h₁ : ElementAt x l k) (h₂ : ElementAt z l k) : x = z := by
  induction h₁ generalizing z with
  | base l =>
    cases h₂ with
    | base => rfl
    | step _ _ _ h => exact absurd h (elementAt_zero z l)
  | step y l k hx ih =>
    cases h₂ with
    | base => exact absurd hx (elementAt_zero x l)
    | step _ _ _ h => exact ih h

theorem elementAt_exists {α : Type} (l : List α) (k : Nat)
    (h1 : 1 ≤ k) (h2 : k ≤ l.length) : ∃ x, ElementAt x l k := by
  induction l generalizing k with
  | nil => simp only [List.length_nil] at h2; omega
  | cons y t ih =>
    cases k with
    | zero => omega
    | succ n =>
      cases n with
      | zero => exact ⟨y, ElementAt.base t⟩
      | succ m =>
        simp only [List.length_cons] at h2
        obtain ⟨x, hx⟩ := ih (m + 1) (by omega) (by omega)
        exact ⟨x, ElementAt.step y t (m + 1) hx⟩

theorem elementAt_iff_append {α : Type} (x : α) (l : List α) (k : Nat) :
    ElementAt x l k ↔ ∃ l1 l2, l = l1 ++ x :: l2 ∧ l1.length + 1 = k := by
  constructor
  · intro h
    induction h with
    | base l => exact ⟨[], l, rfl, rfl⟩
    | step y l k _ ih =>
      obtain ⟨l1, l2, rfl, rfl⟩ := ih
      exact ⟨y :: l1, l2, rfl, rfl⟩
  · rintro ⟨l1, l2, rfl, rfl⟩
    induction l1 with
    | nil => exact ElementAt.base l2
    | cons y t ih => exact ElementAt.step y (t ++ x :: l2) (t.length + 1) ih
