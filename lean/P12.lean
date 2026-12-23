-- P12 : décoder une liste codée par plages

-- Repris de P11 (nécessaire pour que ce fichier soit indépendant)

inductive RLItem (α : Type) where
  | one : α → RLItem α
  | many : Nat → α → RLItem α

-- P12

inductive DecodeMod {α : Type} : List (RLItem α) → List α → Prop where
  | nil : DecodeMod [] []
  | one (x : α) (items : List (RLItem α)) (l : List α) :
      DecodeMod items l → DecodeMod (.one x :: items) (x :: l)
  | many (n : Nat) (x : α) (items : List (RLItem α)) (l : List α) :
      DecodeMod items l → DecodeMod (.many n x :: items) (List.replicate n x ++ l)

example : DecodeMod [.many 2 'a', .one 'b'] ['a', 'a', 'b'] := by
  have h := DecodeMod.many 2 'a' [.one 'b'] ['b'] (DecodeMod.one 'b' [] [] DecodeMod.nil)
  exact h

theorem decodeMod_exists {α : Type} (items : List (RLItem α)) : ∃ l, DecodeMod items l := by
  induction items with
  | nil => exact ⟨[], .nil⟩
  | cons it rest ih =>
    obtain ⟨l, hl⟩ := ih
    cases it with
    | one x => exact ⟨x :: l, .one x rest l hl⟩
    | many n x => exact ⟨List.replicate n x ++ l, .many n x rest l hl⟩

theorem decodeMod_unique {α : Type} {items : List (RLItem α)} {l₁ l₂ : List α}
    (h₁ : DecodeMod items l₁) (h₂ : DecodeMod items l₂) : l₁ = l₂ := by
  induction h₁ generalizing l₂ with
  | nil => cases h₂; rfl
  | one x items l _ ih =>
    cases h₂ with
    | one _ _ l' h' => rw [ih h']
  | many n x items l _ ih =>
    cases h₂ with
    | many _ _ _ l' h' => rw [ih h']

theorem decodeMod_many_inv {α : Type} {n : Nat} {x : α} {items : List (RLItem α)} {l : List α}
    (h : DecodeMod (.many n x :: items) l) :
    ∃ l', DecodeMod items l' ∧ l = List.replicate n x ++ l' := by
  cases h with
  | many _ _ _ l' h' => exact ⟨l', h', rfl⟩
