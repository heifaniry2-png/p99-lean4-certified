-- P11 : codage par plages modifié

-- Repris de P04, P09, P10 (nécessaire pour que ce fichier soit indépendant)

inductive MyLength {α : Type} : List α → Nat → Prop where
  | nil : MyLength [] 0
  | cons (y : α) (l : List α) (n : Nat) : MyLength l n → MyLength (y :: l) (n + 1)

theorem myLength_correct {α : Type} {l : List α} {n : Nat}
    (h : MyLength l n) : n = l.length := by
  induction h with
  | nil => rfl
  | cons y l n _ ih => subst ih; rfl

theorem myLength_unique {α : Type} {l : List α} {n m : Nat}
    (h₁ : MyLength l n) (h₂ : MyLength l m) : n = m :=
  (myLength_correct h₁).trans (myLength_correct h₂).symm

inductive Pack {α : Type} : List α → List (List α) → Prop where
  | nil : Pack [] []
  | single (x : α) : Pack [x] [[x]]
  | same (x : α) (l g : List α) (gs : List (List α)) :
      Pack (x :: l) ((x :: g) :: gs) → Pack (x :: x :: l) ((x :: x :: g) :: gs)
  | diff (x y : α) (l : List α) (gs : List (List α)) :
      x ≠ y → Pack (y :: l) gs → Pack (x :: y :: l) ([x] :: gs)

theorem pack_example : Pack ['a', 'a', 'b'] [['a', 'a'], ['b']] :=
  .same 'a' ['b'] [] [['b']] (.diff 'a' 'b' [] [['b']] (by decide) (.single 'b'))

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

inductive MapRel {β γ : Type} (R : β → γ → Prop) : List β → List γ → Prop where
  | nil : MapRel R [] []
  | cons (b : β) (c : γ) (bs : List β) (cs : List γ) :
      R b c → MapRel R bs cs → MapRel R (b :: bs) (c :: cs)

inductive GroupCode {α : Type} : List α → Nat × α → Prop where
  | mk (x : α) (g : List α) (n : Nat) : MyLength (x :: g) n → GroupCode (x :: g) (n, x)

inductive Encode {α : Type} (l : List α) (cs : List (Nat × α)) : Prop where
  | mk (gs : List (List α)) : Pack l gs → MapRel GroupCode gs cs → Encode l cs

theorem encode_example : Encode ['a', 'a', 'b'] [(2, 'a'), (1, 'b')] :=
  .mk [['a', 'a'], ['b']] pack_example
    (.cons _ _ _ _ (.mk 'a' ['a'] 2 (.cons 'a' ['a'] 1 (.cons 'a' [] 0 .nil)))
      (.cons _ _ _ _ (.mk 'b' [] 1 (.cons 'b' [] 0 .nil)) .nil))

theorem pack_codes {α : Type} {l : List α} {gs : List (List α)}
    (h : Pack l gs) : ∃ cs, MapRel GroupCode gs cs := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | single x => exact ⟨[(1, x)], .cons _ _ _ _ (.mk x [] 1 (.cons x [] 0 .nil)) .nil⟩
  | same x l g gs _ ih =>
    obtain ⟨cs, hcs⟩ := ih
    cases hcs with
    | cons _ c _ cs' hc hrest =>
      cases hc with
      | mk _ _ n hn =>
        exact ⟨(n + 1, x) :: cs',
          .cons _ _ _ _ (.mk x (x :: g) (n + 1) (.cons x (x :: g) n hn)) hrest⟩
  | diff x y l gs _ _ ih =>
    obtain ⟨cs, hcs⟩ := ih
    exact ⟨(1, x) :: cs, .cons _ _ _ _ (.mk x [] 1 (.cons x [] 0 .nil)) hcs⟩

theorem encode_exists {α : Type} [DecidableEq α] (l : List α) : ∃ cs, Encode l cs := by
  obtain ⟨gs, hp⟩ := pack_exists l
  obtain ⟨cs, hc⟩ := pack_codes hp
  exact ⟨cs, .mk gs hp hc⟩

theorem groupCode_unique {α : Type} {g : List α} {c₁ c₂ : Nat × α}
    (h₁ : GroupCode g c₁) (h₂ : GroupCode g c₂) : c₁ = c₂ := by
  cases h₁ with
  | mk x g n hn =>
    cases h₂ with
    | mk _ _ m hm => rw [myLength_unique hn hm]

theorem mapRel_unique {β γ : Type} {R : β → γ → Prop}
    (hR : ∀ b c₁ c₂, R b c₁ → R b c₂ → c₁ = c₂) {bs : List β} {cs₁ cs₂ : List γ}
    (h₁ : MapRel R bs cs₁) (h₂ : MapRel R bs cs₂) : cs₁ = cs₂ := by
  induction h₁ generalizing cs₂ with
  | nil => cases h₂; rfl
  | cons b c bs cs hc _ ih =>
    cases h₂ with
    | cons _ c' _ cs' hc' h' => rw [hR b c c' hc hc', ih h']

theorem encode_unique {α : Type} {l : List α} {c₁ c₂ : List (Nat × α)}
    (h₁ : Encode l c₁) (h₂ : Encode l c₂) : c₁ = c₂ := by
  cases h₁ with
  | mk gs hp hm =>
    cases h₂ with
    | mk gs' hp' hm' =>
      rw [pack_unique hp hp'] at hm
      exact mapRel_unique (R := GroupCode) (fun _ _ _ h₁ h₂ => groupCode_unique h₁ h₂) hm hm'

-- P11

inductive RLItem (α : Type) where
  | one : α → RLItem α
  | many : Nat → α → RLItem α

inductive ModItem {α : Type} : Nat × α → RLItem α → Prop where
  | one (x : α) : ModItem (1, x) (.one x)
  | many (n : Nat) (x : α) : 2 ≤ n → ModItem (n, x) (.many n x)

inductive EncodeMod {α : Type} (l : List α) (items : List (RLItem α)) : Prop where
  | mk (cs : List (Nat × α)) : Encode l cs → MapRel ModItem cs items → EncodeMod l items

example : EncodeMod ['a', 'a', 'b'] [.many 2 'a', .one 'b'] :=
  .mk [(2, 'a'), (1, 'b')] encode_example
    (.cons _ _ _ _ (.many 2 'a' (by decide)) (.cons _ _ _ _ (.one 'b') .nil))

theorem modItem_unique {α : Type} {c : Nat × α} {i₁ i₂ : RLItem α}
    (h₁ : ModItem c i₁) (h₂ : ModItem c i₂) : i₁ = i₂ := by
  cases h₁ with
  | one x =>
    cases h₂ with
    | one => rfl
    | many _ _ hn => exact absurd hn (by decide)
  | many n x hn =>
    cases h₂ with
    | one => exact absurd hn (by decide)
    | many => rfl

theorem modItem_exists {α : Type} (n : Nat) (x : α) (hn : 1 ≤ n) : ∃ i, ModItem (n, x) i := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    cases m with
    | zero => exact ⟨.one x, .one x⟩
    | succ k => exact ⟨.many (k + 1 + 1) x, .many (k + 1 + 1) x (by omega)⟩

theorem codes_mod_exists {α : Type} {gs : List (List α)} {cs : List (Nat × α)}
    (h : MapRel GroupCode gs cs) : ∃ items, MapRel ModItem cs items := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | cons b c bs cs hc _ ih =>
    cases hc with
    | mk x g n hn =>
      have hlen := myLength_correct hn
      simp only [List.length_cons] at hlen
      obtain ⟨i, hi⟩ := modItem_exists n x (by omega)
      obtain ⟨items, hitems⟩ := ih
      exact ⟨i :: items, .cons _ _ _ _ hi hitems⟩

theorem encodeMod_exists {α : Type} [DecidableEq α] (l : List α) :
    ∃ items, EncodeMod l items := by
  obtain ⟨cs, he⟩ := encode_exists l
  cases he with
  | mk gs hp hm =>
    obtain ⟨items, hi⟩ := codes_mod_exists hm
    exact ⟨items, .mk cs (.mk gs hp hm) hi⟩

theorem encodeMod_unique {α : Type} {l : List α} {i₁ i₂ : List (RLItem α)}
    (h₁ : EncodeMod l i₁) (h₂ : EncodeMod l i₂) : i₁ = i₂ := by
  cases h₁ with
  | mk cs he hm =>
    cases h₂ with
    | mk cs' he' hm' =>
      rw [encode_unique he he'] at hm
      exact mapRel_unique (R := ModItem) (fun _ _ _ h₁ h₂ => modItem_unique h₁ h₂) hm hm'
