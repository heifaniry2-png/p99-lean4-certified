-- P08 : éliminer les doublons consécutifs

inductive Compress {α : Type} : List α → List α → Prop where
  | nil : Compress [] []
  | single (x : α) : Compress [x] [x]
  | dup (x : α) (l r : List α) : Compress (x :: l) r → Compress (x :: x :: l) r
  | diff (x y : α) (l r : List α) :
      x ≠ y → Compress (y :: l) r → Compress (x :: y :: l) (x :: r)

inductive NoAdjDup {α : Type} : List α → Prop where
  | nil : NoAdjDup []
  | single (x : α) : NoAdjDup [x]
  | cons (x y : α) (l : List α) : x ≠ y → NoAdjDup (y :: l) → NoAdjDup (x :: y :: l)

example : Compress ['a', 'a', 'b', 'c', 'c'] ['a', 'b', 'c'] :=
  .dup 'a' _ _ (.diff 'a' 'b' _ _ (by decide)
    (.diff 'b' 'c' _ _ (by decide) (.dup 'c' _ _ (.single 'c'))))

theorem compress_head {α : Type} (y : α) (l r : List α) (h : Compress (y :: l) r) :
    ∃ r', r = y :: r' := by
  induction l generalizing y r with
  | nil =>
    cases h with
    | single => exact ⟨[], rfl⟩
  | cons z u ih =>
    cases h with
    | dup _ _ _ h' => exact ih _ _ h'
    | diff _ _ _ r' _ _ => exact ⟨r', rfl⟩

theorem compress_noAdjDup {α : Type} {l r : List α} (h : Compress l r) : NoAdjDup r := by
  induction h with
  | nil => exact .nil
  | single x => exact .single x
  | dup x l r _ ih => exact ih
  | diff x y l r hne hc ih =>
    obtain ⟨r', rfl⟩ := compress_head y l r hc
    exact .cons x y r' hne ih

theorem compress_unique {α : Type} {l r₁ r₂ : List α}
    (h₁ : Compress l r₁) (h₂ : Compress l r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | nil => cases h₂; rfl
  | single x => cases h₂; rfl
  | dup x l r _ ih =>
    cases h₂ with
    | dup _ _ _ h' => exact ih h'
    | diff _ _ _ _ hne _ => exact absurd rfl hne
  | diff x y l r hne _ ih =>
    cases h₂ with
    | dup _ _ _ _ => exact absurd rfl hne
    | diff _ _ _ _ _ h' => rw [ih h']

theorem compress_exists {α : Type} [DecidableEq α] (l : List α) : ∃ r, Compress l r := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons x t ih =>
    cases t with
    | nil => exact ⟨[x], .single x⟩
    | cons y u =>
      obtain ⟨r, hr⟩ := ih
      by_cases hxy : x = y
      · subst hxy
        exact ⟨r, .dup x u r hr⟩
      · exact ⟨x :: r, .diff x y u r hxy hr⟩
