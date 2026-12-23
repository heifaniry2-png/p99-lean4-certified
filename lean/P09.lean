-- P09 : regrouper les doublons consécutifs

inductive Pack {α : Type} : List α → List (List α) → Prop where
  | nil : Pack [] []
  | single (x : α) : Pack [x] [[x]]
  | same (x : α) (l g : List α) (gs : List (List α)) :
      Pack (x :: l) ((x :: g) :: gs) → Pack (x :: x :: l) ((x :: x :: g) :: gs)
  | diff (x y : α) (l : List α) (gs : List (List α)) :
      x ≠ y → Pack (y :: l) gs → Pack (x :: y :: l) ([x] :: gs)

theorem pack_example : Pack ['a', 'a', 'b'] [['a', 'a'], ['b']] :=
  .same 'a' ['b'] [] [['b']] (.diff 'a' 'b' [] [['b']] (by decide) (.single 'b'))

theorem pack_flatten {α : Type} {l : List α} {gs : List (List α)}
    (h : Pack l gs) : gs.flatten = l := by
  induction h with
  | nil => rfl
  | single x => rfl
  | same x l g gs _ ih => exact congrArg (List.cons x) ih
  | diff x y l gs _ _ ih => exact congrArg (List.cons x) ih

theorem pack_head {α : Type} (y : α) (l : List α) (gs : List (List α))
    (h : Pack (y :: l) gs) : ∃ g gs', gs = (y :: g) :: gs' := by
  cases h with
  | single => exact ⟨_, _, rfl⟩
  | same _ _ _ _ _ => exact ⟨_, _, rfl⟩
  | diff _ _ _ _ _ _ => exact ⟨_, _, rfl⟩

theorem pack_unique {α : Type} {l : List α} {g₁ g₂ : List (List α)}
    (h₁ : Pack l g₁) (h₂ : Pack l g₂) : g₁ = g₂ := by
  induction h₁ generalizing g₂ with
  | nil => cases h₂; rfl
  | single x => cases h₂; rfl
  | same x l g gs _ ih =>
    cases h₂ with
    | same _ _ g' gs' h' => cases ih h'; rfl
    | diff _ _ _ _ hne _ => exact absurd rfl hne
  | diff x y l gs hne _ ih =>
    cases h₂ with
    | same _ _ _ _ _ => exact absurd rfl hne
    | diff _ _ _ _ _ h' => rw [ih h']

theorem pack_exists {α : Type} [DecidableEq α] (l : List α) : ∃ gs, Pack l gs := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons x t ih =>
    cases t with
    | nil => exact ⟨[[x]], .single x⟩
    | cons y u =>
      obtain ⟨gs, hgs⟩ := ih
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨g, gs', rfl⟩ := pack_head x u gs hgs
        exact ⟨(x :: x :: g) :: gs', .same x u g gs' hgs⟩
      · exact ⟨[x] :: gs, .diff x y u gs hxy hgs⟩
