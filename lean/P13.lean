-- P13 : codage par plages, version directe

-- Repris de P11, P12 (nécessaire pour que ce fichier soit indépendant)

inductive RLItem (α : Type) where
  | one : α → RLItem α
  | many : Nat → α → RLItem α

inductive DecodeMod {α : Type} : List (RLItem α) → List α → Prop where
  | nil : DecodeMod [] []
  | one (x : α) (items : List (RLItem α)) (l : List α) :
      DecodeMod items l → DecodeMod (.one x :: items) (x :: l)
  | many (n : Nat) (x : α) (items : List (RLItem α)) (l : List α) :
      DecodeMod items l → DecodeMod (.many n x :: items) (List.replicate n x ++ l)

theorem decodeMod_many_inv {α : Type} {n : Nat} {x : α} {items : List (RLItem α)} {l : List α}
    (h : DecodeMod (.many n x :: items) l) :
    ∃ l', DecodeMod items l' ∧ l = List.replicate n x ++ l' := by
  cases h with
  | many _ _ _ l' h' => exact ⟨l', h', rfl⟩

-- P13

inductive EncodeDirect {α : Type} : List α → List (RLItem α) → Prop where
  | nil : EncodeDirect [] []
  | single (x : α) : EncodeDirect [x] [.one x]
  | two (x : α) (l : List α) (items : List (RLItem α)) :
      EncodeDirect (x :: l) (.one x :: items) →
      EncodeDirect (x :: x :: l) (.many 2 x :: items)
  | more (x : α) (l : List α) (n : Nat) (items : List (RLItem α)) :
      EncodeDirect (x :: l) (.many n x :: items) →
      EncodeDirect (x :: x :: l) (.many (n + 1) x :: items)
  | diff (x y : α) (l : List α) (items : List (RLItem α)) :
      x ≠ y → EncodeDirect (y :: l) items → EncodeDirect (x :: y :: l) (.one x :: items)

example : EncodeDirect ['a', 'a', 'a', 'b'] [.many 3 'a', .one 'b'] :=
  .more 'a' _ 2 _ (.two 'a' _ _ (.diff 'a' 'b' _ _ (by decide) (.single 'b')))

theorem encodeDirect_decode {α : Type} {l : List α} {items : List (RLItem α)}
    (h : EncodeDirect l items) : DecodeMod items l := by
  induction h with
  | nil => exact .nil
  | single x => exact .one x [] [] .nil
  | two x l items _ ih =>
    cases ih with
    | one _ _ _ h' => exact .many 2 x items l h'
  | more x l n items _ ih =>
    obtain ⟨l', h', heq⟩ := decodeMod_many_inv ih
    rw [heq]
    exact .many (n + 1) x items l' h'
  | diff x y l items _ _ ih => exact .one x items (y :: l) ih

theorem encodeDirect_unique {α : Type} {l : List α} {i₁ i₂ : List (RLItem α)}
    (h₁ : EncodeDirect l i₁) (h₂ : EncodeDirect l i₂) : i₁ = i₂ := by
  induction h₁ generalizing i₂ with
  | nil => cases h₂; rfl
  | single x => cases h₂; rfl
  | two x l items _ ih =>
    cases h₂ with
    | two _ _ _ h' => cases ih h'; rfl
    | more _ _ _ _ h' => cases ih h'
    | diff _ _ _ _ hne _ => exact absurd rfl hne
  | more x l n items _ ih =>
    cases h₂ with
    | two _ _ _ h' => cases ih h'
    | more _ _ _ _ h' => cases ih h'; rfl
    | diff _ _ _ _ hne _ => exact absurd rfl hne
  | diff x y l items hne _ ih =>
    cases h₂ with
    | two _ _ _ _ => exact absurd rfl hne
    | more _ _ _ _ _ => exact absurd rfl hne
    | diff _ _ _ _ _ h' => rw [ih h']
