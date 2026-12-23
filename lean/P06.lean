-- P06 : palindrome

-- Repris de P05 (nécessaire pour que ce fichier soit indépendant)

inductive MyReverse {α : Type} : List α → List α → Prop where
  | nil : MyReverse [] []
  | cons (x : α) (l r : List α) : MyReverse l r → MyReverse (x :: l) (r ++ [x])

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

theorem myReverse_iff {α : Type} (l r : List α) :
    MyReverse l r ↔ l.reverse = r := by
  constructor
  · intro h
    exact (myReverse_correct h).symm
  · rintro rfl
    exact myReverse_complete l

-- P06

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
