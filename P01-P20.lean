-- P01 : dernier élément

inductive MyLast {α : Type} (x : α) : List α → Prop where
  | base : MyLast x [x]
  | step (y : α) (l : List α) : MyLast x l → MyLast x (y :: l)

example : MyLast 'd' ['a', 'b', 'c', 'd'] :=
  .step 'a' _ (.step 'b' _ (.step 'c' _ .base))

theorem myLast_nil {α : Type} (x : α) : ¬ MyLast x [] := by
  intro h
  cases h

theorem myLast_mem {α : Type} {x : α} {l : List α} (h : MyLast x l) : x ∈ l := by
  induction h with
  | base => exact List.Mem.head []
  | step y l _ ih => exact List.Mem.tail y ih

theorem myLast_unique {α : Type} {x z : α} {l : List α}
    (h₁ : MyLast x l) (h₂ : MyLast z l) : x = z := by
  induction h₁ generalizing z with
  | base =>
    cases h₂ with
    | base => rfl
    | step _ _ h => exact absurd h (myLast_nil z)
  | step y l hx ih =>
    cases h₂ with
    | base => exact absurd hx (myLast_nil x)
    | step _ _ h => exact ih h

theorem myLast_exists {α : Type} (l : List α) (hne : l ≠ []) : ∃ x, MyLast x l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons y t ih =>
    cases t with
    | nil => exact ⟨y, MyLast.base⟩
    | cons z u =>
      obtain ⟨x, hx⟩ := ih (List.cons_ne_nil z u)
      exact ⟨x, MyLast.step y (z :: u) hx⟩

theorem myLast_iff_append {α : Type} (x : α) (l : List α) :
    MyLast x l ↔ ∃ l1, l = l1 ++ [x] := by
  constructor
  · intro h
    induction h with
    | base => exact ⟨[], rfl⟩
    | step y l _ ih =>
      obtain ⟨l1, rfl⟩ := ih
      exact ⟨y :: l1, rfl⟩
  · rintro ⟨l1, rfl⟩
    induction l1 with
    | nil => exact MyLast.base
    | cons y t ih => exact MyLast.step y (t ++ [x]) ih


-- P02 : avant-dernier élément

inductive LastButOne {α : Type} (x : α) : List α → Prop where
  | base (y : α) : LastButOne x [x, y]
  | step (y z : α) (l : List α) : LastButOne x (z :: l) → LastButOne x (y :: z :: l)

example : LastButOne 'c' ['a', 'b', 'c', 'd'] :=
  .step 'a' 'b' _ (.step 'b' 'c' _ (.base 'd'))

theorem lastButOne_nil {α : Type} (x : α) : ¬ LastButOne x [] := by
  intro h
  cases h

theorem lastButOne_single {α : Type} (x y : α) : ¬ LastButOne x [y] := by
  intro h
  cases h

theorem lastButOne_mem {α : Type} {x : α} {l : List α} (h : LastButOne x l) : x ∈ l := by
  induction h with
  | base y => exact List.Mem.head _
  | step y z l _ ih => exact List.Mem.tail y ih

theorem lastButOne_unique {α : Type} {x w : α} {l : List α}
    (h₁ : LastButOne x l) (h₂ : LastButOne w l) : x = w := by
  induction h₁ generalizing w with
  | base y =>
    cases h₂ with
    | base => rfl
    | step _ _ _ h => exact absurd h (lastButOne_single w y)
  | step y z l hx ih =>
    cases h₂ with
    | base => exact absurd hx (lastButOne_single x z)
    | step _ _ _ h => exact ih h

theorem lastButOne_exists {α : Type} (a b : α) (t : List α) :
    ∃ x, LastButOne x (a :: b :: t) := by
  induction t generalizing a b with
  | nil => exact ⟨a, LastButOne.base b⟩
  | cons c u ih =>
    obtain ⟨x, hx⟩ := ih b c
    exact ⟨x, LastButOne.step a b (c :: u) hx⟩

theorem lastButOne_iff_append {α : Type} (x : α) (l : List α) :
    LastButOne x l ↔ ∃ l1 y, l = l1 ++ [x, y] := by
  constructor
  · intro h
    induction h with
    | base y => exact ⟨[], y, rfl⟩
    | step y z l _ ih =>
      obtain ⟨l1, v, hl⟩ := ih
      exact ⟨y :: l1, v, by simp [hl]⟩
  · rintro ⟨l1, v, rfl⟩
    induction l1 with
    | nil => exact LastButOne.base v
    | cons y t ih =>
      cases t with
      | nil => exact LastButOne.step y x [v] (LastButOne.base v)
      | cons z u => exact LastButOne.step y z (u ++ [x, v]) ih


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


-- P04 : nombre d éléments

inductive MyLength {α : Type} : List α → Nat → Prop where
  | nil : MyLength [] 0
  | cons (y : α) (l : List α) (n : Nat) : MyLength l n → MyLength (y :: l) (n + 1)

example : MyLength ['a', 'b', 'c'] 3 :=
  .cons 'a' _ 2 (.cons 'b' _ 1 (.cons 'c' _ 0 .nil))

theorem myLength_correct {α : Type} {l : List α} {n : Nat}
    (h : MyLength l n) : n = l.length := by
  induction h with
  | nil => rfl
  | cons y l n _ ih => subst ih; rfl

theorem myLength_complete {α : Type} (l : List α) : MyLength l l.length := by
  induction l with
  | nil => exact MyLength.nil
  | cons y t ih => exact MyLength.cons y t t.length ih

theorem myLength_unique {α : Type} {l : List α} {n m : Nat}
    (h₁ : MyLength l n) (h₂ : MyLength l m) : n = m :=
  (myLength_correct h₁).trans (myLength_correct h₂).symm

theorem myLength_iff {α : Type} (l : List α) (n : Nat) :
    MyLength l n ↔ l.length = n := by
  constructor
  · intro h
    exact (myLength_correct h).symm
  · rintro rfl
    exact myLength_complete l

theorem myLength_append {α : Type} {l1 l2 : List α} {n m : Nat}
    (h₁ : MyLength l1 n) (h₂ : MyLength l2 m) : MyLength (l1 ++ l2) (n + m) := by
  induction h₁ with
  | nil => simp only [List.nil_append, Nat.zero_add]; exact h₂
  | cons y l n _ ih =>
    rw [Nat.add_right_comm]
    exact MyLength.cons y (l ++ l2) (n + m) ih


-- P05 : inverser une liste

inductive MyReverse {α : Type} : List α → List α → Prop where
  | nil : MyReverse [] []
  | cons (x : α) (l r : List α) : MyReverse l r → MyReverse (x :: l) (r ++ [x])

example : MyReverse ['a', 'b', 'c'] ['c', 'b', 'a'] :=
  .cons 'a' ['b', 'c'] ['c', 'b'] (.cons 'b' ['c'] ['c'] (.cons 'c' [] [] .nil))

theorem myReverse_correct {α : Type} {l r : List α}
    (h : MyReverse l r) : r = l.reverse := by
  induction h with
  | nil => rfl
  | cons x l r _ ih => subst ih; simp

theorem myReverse_complete {α : Type} (l : List α) : MyReverse l l.reverse := by
  induction l with
  | nil => exact MyReverse.nil
  | cons x t ih =>
    rw [List.reverse_cons]
    exact MyReverse.cons x t t.reverse ih

theorem myReverse_unique {α : Type} {l r₁ r₂ : List α}
    (h₁ : MyReverse l r₁) (h₂ : MyReverse l r₂) : r₁ = r₂ :=
  (myReverse_correct h₁).trans (myReverse_correct h₂).symm

theorem myReverse_iff {α : Type} (l r : List α) :
    MyReverse l r ↔ l.reverse = r := by
  constructor
  · intro h
    exact (myReverse_correct h).symm
  · rintro rfl
    exact myReverse_complete l

theorem myReverse_length {α : Type} {l r : List α}
    (h : MyReverse l r) : r.length = l.length := by
  induction h with
  | nil => rfl
  | cons x l r _ ih => simp [ih]

theorem myReverse_symm {α : Type} {l r : List α}
    (h : MyReverse l r) : MyReverse r l := by
  have hr := myReverse_correct h
  subst hr
  have h2 := myReverse_complete l.reverse
  rw [List.reverse_reverse] at h2
  exact h2


-- P06 : palindrome

inductive Palindrome {α : Type} : List α → Prop where
  | mk (l : List α) : MyReverse l l → Palindrome l

example : Palindrome ['x', 'a', 'm', 'a', 'x'] :=
  .mk _ ((myReverse_iff _ _).mpr rfl)

theorem palindrome_iff {α : Type} (l : List α) : Palindrome l ↔ l.reverse = l := by
  constructor
  · intro h
    cases h with
    | mk hr => exact (myReverse_iff l l).mp hr
  · intro h
    exact .mk l ((myReverse_iff l l).mpr h)

theorem palindrome_nil {α : Type} : Palindrome ([] : List α) :=
  (palindrome_iff []).mpr rfl

theorem palindrome_single {α : Type} (x : α) : Palindrome [x] :=
  (palindrome_iff [x]).mpr rfl

theorem palindrome_wrap {α : Type} (x : α) (l : List α) (h : Palindrome l) :
    Palindrome (x :: l ++ [x]) := by
  rw [palindrome_iff] at h ⊢
  simp [h]


-- P07 : aplatir une liste imbriquée

inductive Nested (α : Type) where
  | atom : α → Nested α
  | nil : Nested α
  | cons : Nested α → Nested α → Nested α

inductive Flatten {α : Type} : Nested α → List α → Prop where
  | atom (x : α) : Flatten (.atom x) [x]
  | nil : Flatten .nil []
  | cons (a b : Nested α) (l₁ l₂ : List α) :
      Flatten a l₁ → Flatten b l₂ → Flatten (.cons a b) (l₁ ++ l₂)

example : Flatten (Nested.cons (.atom 'a')
    (.cons (.cons (.atom 'b') (.cons (.atom 'c') .nil)) .nil)) ['a', 'b', 'c'] := by
  have h := Flatten.cons _ _ _ _ (Flatten.atom 'a')
    (Flatten.cons _ _ _ _
      (Flatten.cons _ _ _ _ (Flatten.atom 'b') (Flatten.cons _ _ _ _ (Flatten.atom 'c') Flatten.nil))
      Flatten.nil)
  exact h

theorem flatten_exists {α : Type} (n : Nested α) : ∃ l, Flatten n l := by
  induction n with
  | atom x => exact ⟨[x], .atom x⟩
  | nil => exact ⟨[], .nil⟩
  | cons a b iha ihb =>
    obtain ⟨l₁, h₁⟩ := iha
    obtain ⟨l₂, h₂⟩ := ihb
    exact ⟨l₁ ++ l₂, .cons a b l₁ l₂ h₁ h₂⟩

theorem flatten_unique {α : Type} {n : Nested α} {l₁ l₂ : List α}
    (h₁ : Flatten n l₁) (h₂ : Flatten n l₂) : l₁ = l₂ := by
  induction h₁ generalizing l₂ with
  | atom x => cases h₂; rfl
  | nil => cases h₂; rfl
  | cons a b la lb _ _ iha ihb =>
    cases h₂ with
    | cons _ _ ma mb hma hmb => rw [iha hma, ihb hmb]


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


-- P10 : codage par plages (à partir de P09)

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


-- P11 : codage par plages modifié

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


-- P12 : décoder une liste codée par plages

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


-- P13 : codage par plages, version directe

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


-- P14 : dupliquer chaque élément

inductive Dupli {α : Type} : List α → List α → Prop where
  | nil : Dupli [] []
  | cons (x : α) (l r : List α) : Dupli l r → Dupli (x :: l) (x :: x :: r)

example : Dupli ['a', 'b', 'c'] ['a', 'a', 'b', 'b', 'c', 'c'] :=
  .cons 'a' _ _ (.cons 'b' _ _ (.cons 'c' _ _ .nil))

theorem dupli_exists {α : Type} (l : List α) : ∃ r, Dupli l r := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons x t ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨x :: x :: r, .cons x t r hr⟩

theorem dupli_unique {α : Type} {l r₁ r₂ : List α}
    (h₁ : Dupli l r₁) (h₂ : Dupli l r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | nil => cases h₂; rfl
  | cons x l r _ ih =>
    cases h₂ with
    | cons _ _ r' h' => rw [ih h']

theorem dupli_length {α : Type} {l r : List α} (h : Dupli l r) :
    r.length = 2 * l.length := by
  induction h with
  | nil => rfl
  | cons x l r _ ih => simp only [List.length_cons]; omega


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


-- P17 : couper une liste en deux

inductive SplitAt {α : Type} : Nat → List α → List α → List α → Prop where
  | zero (l : List α) : SplitAt 0 l [] l
  | succ (n : Nat) (x : α) (l l₁ l₂ : List α) :
      SplitAt n l l₁ l₂ → SplitAt (n + 1) (x :: l) (x :: l₁) l₂

example : SplitAt 3 ['a', 'b', 'c', 'd', 'e'] ['a', 'b', 'c'] ['d', 'e'] :=
  .succ 2 'a' _ _ _ (.succ 1 'b' _ _ _ (.succ 0 'c' _ _ _ (.zero _)))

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


-- P18 : extraire une tranche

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


-- P19 : rotation de n places vers la gauche

inductive Rotate {α : Type} (n : Nat) (l r : List α) : Prop where
  | mk (a b : List α) : SplitAt n l a b → r = b ++ a → Rotate n l r

example : Rotate 3 ['a', 'b', 'c', 'd', 'e'] ['d', 'e', 'a', 'b', 'c'] :=
  .mk ['a', 'b', 'c'] ['d', 'e']
    (.succ 2 'a' _ _ _ (.succ 1 'b' _ _ _ (.succ 0 'c' _ _ _ (.zero _)))) rfl

theorem rotate_exists {α : Type} (n : Nat) (l : List α) (h : n ≤ l.length) :
    ∃ r, Rotate n l r := by
  obtain ⟨a, b, hs⟩ := splitAt_exists n l h
  exact ⟨b ++ a, .mk a b hs rfl⟩

theorem rotate_unique {α : Type} {n : Nat} {l r₁ r₂ : List α}
    (h₁ : Rotate n l r₁) (h₂ : Rotate n l r₂) : r₁ = r₂ := by
  cases h₁ with
  | mk a b hs he =>
    cases h₂ with
    | mk a' b' hs' he' =>
      obtain ⟨e1, e2⟩ := splitAt_unique hs hs'
      subst e1
      subst e2
      rw [he, he']

theorem rotate_length {α : Type} {n : Nat} {l r : List α} (h : Rotate n l r) :
    r.length = l.length := by
  cases h with
  | mk a b hs he =>
    obtain ⟨e, _⟩ := splitAt_correct hs
    subst he
    subst e
    rw [List.length_append, List.length_append, Nat.add_comm]

theorem rotate_mem {α : Type} {n : Nat} {l r : List α} (h : Rotate n l r) (z : α) :
    z ∈ r ↔ z ∈ l := by
  cases h with
  | mk a b hs he =>
    obtain ⟨e, _⟩ := splitAt_correct hs
    subst he
    subst e
    simp [or_comm]

theorem rotate_zero {α : Type} (l : List α) : Rotate 0 l l :=
  .mk [] l (.zero l) (by simp)


-- P20 : retirer le K-ième élément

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
