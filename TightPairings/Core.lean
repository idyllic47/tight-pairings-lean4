import Std

namespace TightPairings

/-- The list is in reverse time order. Pair its newest entry with one
older entry, then cover exactly the remaining positions. -/
inductive Cover (rel : Int → Int → Prop) : List Int → Prop where
  | nil : Cover rel []
  | pair {x : Int} {xs : List Int} (j : Fin xs.length)
      (edge : rel xs[j] x) (rest : Cover rel (xs.eraseIdx j)) : Cover rel (x :: xs)

theorem cover_cons_iff {rel : Int → Int → Prop} {x : Int} {xs : List Int} :
    Cover rel (x :: xs) ↔ ∃ j : Fin xs.length, rel xs[j] x ∧ Cover rel (xs.eraseIdx j) := by
  constructor
  · intro h
    cases h with
    | pair j e h => exact ⟨j, e, h⟩
  · rintro ⟨j, e, h⟩
    exact .pair j e h

def HasAscPairing {r : Nat} (a : Fin (2*r) → Int) :=
  Cover (· < ·) (List.ofFn a).reverse

def HasDescPairing {r : Nat} (a : Fin (2*r) → Int) :=
  Cover (· > ·) (List.ofFn a).reverse

def IsGoodWindow {r : Nat} (a : Fin (2*r) → Int) :=
  HasAscPairing a ∨ HasDescPairing a

def window {n : Nat} (a : Fin n → Int) (r s : Nat) (h : s + 2*r ≤ n)
    (i : Fin (2*r)) : Int := a ⟨s+i.val, by omega⟩

def IsAvoidingSeq {n : Nat} (r : Nat) (a : Fin n → Int) :=
  Function.Injective a ∧ ∀ s (h : s + 2*r ≤ n), ¬ IsGoodWindow (window a r s h)

/-- Each exposed position is a possible partner for the inserted last value.
The two inequalities cut out an interval in the ordered set of insertion ranks. -/
theorem avoiding_insert_iff (xs : List Int) (x : Int) :
    ¬ (Cover (· < ·) (x :: xs) ∨ Cover (· > ·) (x :: xs)) ↔
    (∀ j : Fin xs.length, Cover (· < ·) (xs.eraseIdx j) → x ≤ xs[j]) ∧
    (∀ j : Fin xs.length, Cover (· > ·) (xs.eraseIdx j) → xs[j] ≤ x) := by
  rw [cover_cons_iff, cover_cons_iff]
  constructor
  · intro h
    exact ⟨fun j hj => Int.le_of_not_gt (fun e => h (.inl ⟨j, e, hj⟩)),
           fun j hj => Int.le_of_not_gt (fun e => h (.inr ⟨j, e, hj⟩))⟩
  · rintro ⟨ha, hd⟩ (⟨j, e, hj⟩ | ⟨j, e, hj⟩)
    · exact (Int.not_lt_of_ge (ha j hj)) e
    · exact (Int.not_lt_of_ge (hd j hj)) e

/-- Executable exact decision procedure. The fuel counts available pairs. -/
def check (rel : Int → Int → Bool) : Nat → List Int → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | k+1, x :: xs => (List.finRange xs.length).any fun j =>
      rel xs[j] x && check rel k (xs.eraseIdx j)

theorem check_correct (rel : Int → Int → Bool) (k : Nat) (xs : List Int)
    (h : xs.length ≤ 2*k) :
    check rel k xs = true ↔ Cover (fun a b => rel a b = true) xs := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
    | cons x xs => simp at h
  | succ k ih =>
    cases xs with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
    | cons x xs =>
      rw [cover_cons_iff]
      simp only [check, List.any_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨j, _, e, hj⟩
        exact ⟨j, e, (ih _ (by simp [List.length_eraseIdx]; have := j.isLt; simp at h; omega)).mp hj⟩
      · rintro ⟨j, e, hj⟩
        exact ⟨j, by simp, e, (ih _ (by simp [List.length_eraseIdx]; have := j.isLt; simp at h; omega)).mpr hj⟩

#print axioms cover_cons_iff
#print axioms avoiding_insert_iff
#print axioms check_correct


theorem sum_erase_partner (w : Int → Int) (xs : List Int) (i : Nat) (h : i < xs.length) :
    (xs.map w).sum = w xs[i] + ((xs.eraseIdx i).map w).sum := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have he := ih i (by simpa using h)
      simp only [List.map_cons, List.sum_cons, List.getElem_cons_succ, List.eraseIdx_cons_succ]
      omega

/-- Every cover has nonnegative total weight if each allowed edge does.
Negative total weight then certifies a failed direction. -/
theorem cover_weight {rel : Int → Int → Prop} {xs : List Int} (w : Int → Int)
    (pairs : Cover rel xs)
    (edges : xs.Pairwise (fun x y => rel y x → 0 ≤ w x + w y)) :
    0 ≤ (xs.map w).sum := by
  induction pairs with
  | nil => simp
  | @pair x xs j edge rest ih =>
    have h₁ := (List.pairwise_cons.mp edges).1 xs[j] (List.getElem_mem ..) edge
    change 0 ≤ w x + w xs[j.val] at h₁
    have h₂ := ih ((List.pairwise_cons.mp edges).2.sublist (List.eraseIdx_sublist _ _))
    have he := sum_erase_partner w xs j j.isLt
    simp only [List.map_cons, List.sum_cons]
    omega

#print axioms sum_erase_partner
#print axioms cover_weight

theorem erase_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    (xs.map f).eraseIdx i = (xs.eraseIdx i).map f := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih => cases i <;> simp [ih]

/-- Local comparison preservation covers finite rank standardization. -/
theorem check_relabel (f : Int → Int) (before after : Int → Int → Bool)
    (k : Nat) (xs : List Int)
    (same : ∀ x ∈ xs, ∀ y ∈ xs, after (f x) (f y) = before x y) :
    check after k (xs.map f) = check before k xs := by
  induction k generalizing xs with
  | zero => cases xs <;> rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.map_cons, check]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true]
      have rest (i : Nat) := ih (xs.eraseIdx i) (fun a ha b hb => same a
        (List.mem_cons_of_mem _ ((List.eraseIdx_sublist ..).subset ha)) b
        (List.mem_cons_of_mem _ ((List.eraseIdx_sublist ..).subset hb)))
      constructor
      · rintro ⟨j, _, he, hr⟩
        let i : Fin xs.length := ⟨j.val, by simpa using j.isLt⟩
        refine ⟨i, by simp, ?_, ?_⟩
        rw [← same xs[i] (by simp) x (by simp)]
        simpa using he
        rwa [erase_map, rest] at hr
      · rintro ⟨i, _, he, hr⟩
        let j : Fin (xs.map f).length := ⟨i.val, by simp⟩
        refine ⟨j, by simp, ?_, ?_⟩
        rw [← same xs[i] (by simp) x (by simp)] at he
        simpa using he
        rwa [erase_map, rest]

#print axioms erase_map
#print axioms check_relabel

def goodTest {r : Nat} (a : Fin (2*r) → Int) : Bool :=
  let xs := (List.ofFn a).reverse
  check (fun u v => decide (u < v)) r xs || check (fun u v => decide (u > v)) r xs

theorem goodTest_iff {r : Nat} (a : Fin (2*r) → Int) :
    goodTest a = true ↔ IsGoodWindow a := by
  unfold goodTest IsGoodWindow HasAscPairing HasDescPairing
  simp only [Bool.or_eq_true]
  have hl : (List.ofFn a).reverse.length ≤ 2*r := by simp
  rw [check_correct (fun u v => decide (u < v)) r _ hl, check_correct (fun u v => decide (u > v)) r _ hl]
  simp

/-- A bounded test over all legal window starts. -/
theorem avoiding_of_test {r n : Nat} (a : Fin n → Int)
    (inj : ∀ i j, a i = a j → i = j)
    (tested : ∀ s : Fin (n+1), (h : s.val + 2*r ≤ n) →
        goodTest (window a r s.val h) = false) : IsAvoidingSeq r a := by
  refine ⟨inj, ?_⟩
  intro s h hg
  have h₁ := tested ⟨s, by omega⟩ h
  have h₂ := (goodTest_iff _).mpr hg
  simp_all

/-- A bound on an increasing potential certifies an upper bound, without
requiring the checker to trust the procedure that found the potential. -/
theorem forces_of_potential {r b : Nat} (a : Fin (2*r+b) → Int)
    (phi : Nat → Nat) (bounded : phi (b+1) ≤ b)
    (step : ∀ s (hs : s ≤ b), ¬ IsGoodWindow (window a r s (by omega)) →
      phi s < phi (s+1)) :
    ∃ s, ∃ h : s + 2*r ≤ 2*r+b, IsGoodWindow (window a r s h) := by
  apply Classical.byContradiction
  intro h
  have grows : ∀ s, s ≤ b+1 → s ≤ phi s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      intro hs
      have previous := ih (by omega)
      have next := step s (by omega) (fun hg => h ⟨s, by omega, hg⟩)
      omega
  have := grows (b+1) (by omega)
  omega

#print axioms forces_of_potential

/-- A walk that always has a strictly lower predecessor within the last
m positions rises at least k above its global lower bound after km steps. -/
theorem height_growth (H : Nat → Int) (m T : Nat) (L : Int)
    (base : ∀ t, t ≤ T → L ≤ H t)
    (prev : ∀ t, m ≤ t → t ≤ T → ∃ i, t ≤ i+m ∧ i < t ∧ H i < H t) :
    ∀ k t, k*m ≤ t → t ≤ T → L + (k : Int) ≤ H t := by
  intro k
  induction k with
  | zero => simpa using base
  | succ k ih =>
    intro t hk ht
    rw [Nat.succ_mul] at hk
    obtain ⟨i, hi, hit, hh⟩ := prev t (by omega) ht
    have := ih i (by omega) (by omega)
    omega

#print axioms height_growth

def witness5 (i : Fin 43) : Int :=
  #[0,33,1,32,31,2,3,30,4,5,29,28,27,26,6,7,8,23,24,25,22,21,20,17,18,19,
    34,35,36,16,15,14,13,37,38,12,39,40,11,10,41,9,42][i.val]!

def witness6 (i : Fin 65) : Int :=
  #[64,15,63,16,62,17,61,18,19,60,59,58,20,57,21,56,22,23,53,54,55,52,
    51,24,25,26,27,28,29,50,49,32,31,30,14,13,33,34,35,36,37,38,12,11,
    10,9,8,39,40,7,41,42,43,6,5,4,44,3,45,46,2,47,1,48,0][i.val]!

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem witness5_avoids : IsAvoidingSeq 5 witness5 := by
  apply avoiding_of_test
  · decide +kernel
  · decide +kernel

theorem witness6_avoids : IsAvoidingSeq 6 witness6 := by
  apply avoiding_of_test
  · decide +kernel
  · decide +kernel

#print axioms goodTest_iff
#print axioms avoiding_of_test
#print axioms witness5_avoids
#print axioms witness6_avoids

/-- The height certificate for the outward wing. Time and heights are integral. -/
def WalkOK (H : Int → Int) (r T : Int) : Prop :=
  (∀ t ≤ T, H t - H (t-1) = 1 ∨ H t - H (t-1) = -1) ∧
  ∀ t, 2*r ≤ t → t ≤ T →
    (∃ i, t-2*r ≤ i ∧ i < t ∧ H i < H t) ∧
    (∃ i, t-2*r ≤ i ∧ i < t ∧ H t < H i)

private theorem walk_neg {H : Int → Int} {r T : Int} (ok : WalkOK H r T) :
    WalkOK (fun t => -H t) r T := by
  refine ⟨fun t ht => ?_, fun t ht he => ?_⟩
  · have := ok.1 t ht
    dsimp
    omega
  · obtain ⟨⟨i, hi, hit, hil⟩, ⟨j, hj, hjt, hjh⟩⟩ := ok.2 t ht he
    exact ⟨⟨j, hj, hjt, by dsimp; omega⟩, ⟨i, hi, hit, by dsimp; omega⟩⟩

/-- Descend to depth d, then alternate between depths d-1 and d. -/
private def depthAt (d j : Int) := if j ≤ d then j else d - (j-d)%2

/-- Number of extra positions before reflection, including the final unit step. -/
def wingSteps (r : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => wingSteps r k + (r - (r-(k+2))%2)

theorem wingSteps_count (r k : Nat) (hr : 2 ≤ r) (hk : k+1 ≤ r) :
    wingSteps r k + (k+r%2)/2 = 1+k*r := by
  induction k with
  | zero => simp [wingSteps]
  | succ k ih =>
    have := ih (by omega)
    rw [wingSteps,Nat.succ_mul]
    by_cases hp : r%2=0 <;> by_cases hq : k%2=0 <;> omega

private theorem extend_walk (k : Nat) (r T P : Int) (H : Int → Int)
    (ok : WalkOK H r T) (room : (k : Int)+2 ≤ r)
    (old : T-r ≤ P ∧ P < T) (gap : H T - H P = (k : Int)+2) :
    ∃ U F, T + (wingSteps r.toNat k : Int) ≤ U ∧ WalkOK F r U ∧ ∀ t ≤ T, F t = H t := by
  induction k generalizing T P H with
  | zero =>
    let G t := if t ≤ T then H t else H T - 1
    have same (t) (ht : t ≤ T) : G t = H t := by simp [G,ht]
    have last : G (T+1) = H T-1 := by simp [G,show ¬ T+1 ≤ T by omega]
    refine ⟨T+1,G,by simp [wingSteps],⟨?_,?_⟩,same⟩
    · intro t ht
      by_cases h : t ≤ T
      · rw [same _ h,same _ (by omega)]; exact ok.1 t h
      · have e : t=T+1 := by omega
        subst t; rw [last,same _ (by omega),show T+1-1=T by omega]; omega
    · intro t hl ht
      by_cases h : t ≤ T
      · obtain ⟨⟨i,hi,hit,hil⟩,⟨j,hj,hjt,hjh⟩⟩ := ok.2 t hl h
        exact ⟨⟨i,hi,hit,by rwa [same _ (by omega),same _ h]⟩,
          ⟨j,hj,hjt,by rwa [same _ h,same _ (by omega)]⟩⟩
      · have e : t=T+1 := by omega
        subst t
        exact ⟨⟨P,by omega,by omega,by rw [same _ (by omega),last]; omega⟩,
          ⟨T,by omega,by omega,by rw [last,same _ (by omega)]; omega⟩⟩
  | succ k ih =>
    let d : Int := (k : Int)+2
    let b := d + 2*((r-d)/2)
    have hd : 2 ≤ d := by dsimp [d]; omega
    have hb : d ≤ b ∧ r-2 ≤ b ∧ b ≤ r := by dsimp [b,d]; omega
    let G t := if t ≤ T then H t else H T - depthAt d (t-T)
    have same (i) (h : i ≤ T) : G i = H i := by simp [G,h]
    have tail (i) (h : T ≤ i) : G i = H T - depthAt d (i-T) := by
      by_cases hi : i = T
      · subst i; simp [G,depthAt,show 0 ≤ d by omega]
      · simp [G,show ¬ i ≤ T by omega]
    have ending : G (T+b) = H T - d := by
      rw [tail _ (by omega)]
      rw [show T+b-T = b by omega]
      unfold depthAt
      dsimp [b]
      split <;> omega
    have gok : WalkOK G r (T+b) := by
      constructor
      · intro t ht
        by_cases h : t ≤ T
        · rw [same _ h, same _ (by omega)]; exact ok.1 t h
        · rw [tail _ (by omega), tail _ (by omega)]
          unfold depthAt
          split <;> split <;> omega
      · intro t hstart ht
        by_cases h : t ≤ T
        · obtain ⟨⟨i, hi, hit, hil⟩, ⟨j, hj, hjt, hjh⟩⟩ := ok.2 t hstart h
          exact ⟨⟨i, hi, hit, by rwa [same _ (by omega), same _ h]⟩,
                 ⟨j, hj, hjt, by rwa [same _ h, same _ (by omega)]⟩⟩
        · have range : 1 ≤ depthAt d (t-T) ∧ depthAt d (t-T) ≤ d := by
            unfold depthAt; split <;> omega
          have g₁ := tail t (by omega)
          have g₂ := same P (by omega)
          have g₃ := same T (by omega)
          dsimp [d] at *
          exact ⟨⟨P, by omega, by omega, by omega⟩, ⟨T, by omega, by omega, by omega⟩⟩
    obtain ⟨U,F,hU,hF,agree⟩ := ih (T+b) T (fun t => -G t) (walk_neg gok)
      (by omega) ⟨by omega, by omega⟩ (by change -G (T+b) - -G T = _; rw [ending,same T (by omega)]; dsimp [d]; omega)
    refine ⟨U, fun t => -F t, ?_, walk_neg hF, ?_⟩
    · simp only [wingSteps,Int.natCast_add]; dsimp [b,d] at *; omega
    · intro t ht
      change -F t = H t
      rw [agree t (by omega), same _ ht]; omega

theorem wing_height (r : Nat) (hr : 3 ≤ r) :
    ∃ H : Int → Int, WalkOK H r (2*(r : Int)-1+(wingSteps r (r-2) : Int)) ∧
      ∀ t ≤ 2*(r : Int)-1, H t = t := by
  let T := 2*(r : Int)-1
  have h : WalkOK id r T := ⟨fun _ _ => Or.inl (by dsimp; omega), fun _ _ _ => by dsimp [T] at *; omega⟩
  obtain ⟨U,F,hU,ok,agree⟩ := extend_walk (r-2) r T (T-r) id h (by omega)
    ⟨by omega, by omega⟩ (by dsimp; omega)
  simp only [Int.toNat_natCast] at hU
  exact ⟨F, ⟨fun t ht => ok.1 t (by dsimp [T] at *; omega),
    fun t hl ht => ok.2 t hl (by dsimp [T] at *; omega)⟩, agree⟩


private theorem sum_diff (F : Nat → Int) (n : Nat) :
    (List.ofFn fun i : Fin n => F (i.val+1) - F i.val).sum = F n - F 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ_last, List.sum_append_int]
    simp only [Fin.val_castSucc, Fin.val_last, List.sum_singleton]
    omega

/-- A cover forces nonnegative total change whenever every edge pays
for the two indexed increments. -/
theorem cover_increment {n : Nat} {a : Fin n → Int} {rel : Int → Int → Prop}
    (inj : Function.Injective a) (F : Nat → Int)
    (edges : ∀ i j : Fin n, i < j → rel (a i) (a j) →
      0 ≤ (F (i.val+1)-F i.val) + (F (j.val+1)-F j.val))
    (hc : Cover rel (List.ofFn a).reverse) : F 0 ≤ F n := by
  classical
  let w (x : Int) := if h : ∃ i, a i = x then
      F (h.choose.val+1) - F h.choose.val else 0
  have hw (i : Fin n) : w (a i) = F (i.val+1) - F i.val := by
    unfold w
    rw [dite_eq_left (show ∃ j, a j = a i from ⟨i,rfl⟩)]
    congr 2 <;> grind [Function.Injective]
  have hsum := cover_weight w hc (by
    rw [List.pairwise_reverse, List.pairwise_iff_getElem]
    intro i j hi hj hij he
    simp only [List.getElem_ofFn] at he ⊢
    rw [hw,hw]
    have := edges ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ hij he
    dsimp at *; omega)
  rw [List.map_reverse, List.sum_reverse_int, List.map_ofFn] at hsum
  change 0 ≤ (List.ofFn fun i => w (a i)).sum at hsum
  simp only [hw] at hsum
  rw [sum_diff] at hsum
  omega

private def clipped (H : Int → Int) (c t : Int) := H (max c t)
private theorem clipped_step {H : Int → Int} {c t : Int} :
    clipped H c t - clipped H c (t-1) =
      if t ≤ c then 0 else H t - H (t-1) := by
  unfold clipped
  split
  · rename_i h; rw [Int.max_eq_left h, Int.max_eq_left (by omega)]; omega
  · rw [Int.max_eq_right (by omega), Int.max_eq_right (by omega)]

/-- Both time orientations use the same suffix certificate. In reflected
order the earlier array index is later in wing time. -/
private theorem wing_excludes {n : Nat} {a : Fin n → Int} {rel : Int → Int → Prop}
    (inj : Function.Injective a) (H : Int → Int) (e c : Int) (rev : Bool)
    (cut : e-n ≤ c ∧ c < e ∧ H e < H c)
    (unit : ∀ t ≤ e, H t - H (t-1) = 1 ∨ H t - H (t-1) = -1)
    (edge : ∀ i j : Fin n, i < j → rel (a i) (a j) →
      let t := if rev then e-i.val else e-n+j.val+1
      H t - H (t-1) = 1) : ¬ Cover rel (List.ofFn a).reverse := by
  intro hc
  let W t := clipped H c t - clipped H c (t-1)
  have pays (s t : Int) (hst : s < t) (ht : t ≤ e) (h : H t-H (t-1)=1) :
      0 ≤ W s + W t := by
    have := unit s (by omega)
    dsimp [W]; rw [clipped_step,clipped_step]
    split <;> split <;> omega
  have ends : clipped H c e < clipped H c (e-n) := by
    simp only [clipped, Int.max_eq_left cut.1, Int.max_eq_right (Int.le_of_lt cut.2.1)]
    exact cut.2.2
  cases rev with
  | false =>
    let F (i : Nat) := clipped H c (e-n+i)
    have inc (i : Nat) : F (i+1)-F i = W (e-n+i+1) := by
      dsimp [F,W]; rw [show e-n+((i:Int)+1) = e-n+i+1 by omega, show e-n+i+1-1 = e-n+i by omega]
    have h := cover_increment inj F (fun i j hij h => by
      rw [inc,inc]; apply pays <;> first | exact edge i j hij h | have := j.isLt; change i.val < j.val at hij; omega) hc
    simp [F] at h
    omega
  | true =>
    let F (i : Nat) := -clipped H c (e-i)
    have inc (i : Nat) : F (i+1)-F i = W (e-i) := by
      dsimp [F,W]; rw [show e-((i: Int)+1) = e-i-1 by omega]; omega
    have h := cover_increment inj F (fun i j hij h => by
      rw [inc,inc,Int.add_comm]; apply pays <;> first | exact edge i j hij h | change i.val < j.val at hij; omega) hc
    simp [F] at h
    omega

#print axioms cover_increment


private def outward (H : Int → Int) (r z : Int) :=
  if H (r+z)-H (r+z-1) = 1 then z else -z

private def wingValue (H : Int → Int) (r z : Int) :=
  if 0 ≤ z then outward H r z else -outward H r (-z)

private theorem wing_reflect (H : Int → Int) (r z : Int) :
    wingValue H r (-z) = -wingValue H r z := by
  simp only [wingValue,outward,Int.neg_neg]
  repeat' split
  all_goals omega

private theorem wing_magnitude (H : Int → Int) (r z : Int) :
    wingValue H r z = z ∨ wingValue H r z = -z := by
  simp only [wingValue,outward]; split <;> split <;> omega

private theorem wing_injective (H : Int → Int) (r : Int) :
    Function.Injective (wingValue H r) := by
  intro x y eqv
  have hx := wing_magnitude H r x
  have hy := wing_magnitude H r y
  apply Classical.byContradiction
  intro hne
  have h : y = -x := by omega
  subst y
  rw [wing_reflect] at eqv
  omega

private theorem wing_core {H : Int → Int} {r : Int}
    (core : ∀ t ≤ 2*r-1, H t = t) {z : Int} (lo : 1-r ≤ z) (hi : z ≤ r-1) :
    wingValue H r z = z := by
  unfold wingValue outward
  split <;> rw [core _ (by omega),core _ (by omega)] <;> split <;> omega

private theorem wing_comparison {H : Int → Int} {r : Int}
    (core : ∀ t ≤ 2*r-1, H t = t) {x y : Int} (lo : 1-r ≤ x) (xy : x < y) :
    wingValue H r x < wingValue H r y ↔ H (r+y)-H (r+y-1)=1 := by
  by_cases h : y ≤ r-1
  · rw [wing_core core lo (by omega),wing_core core (by omega) h,
        core _ (by omega),core _ (by omega)]
    omega
  · have hm := wing_magnitude H r x
    unfold wingValue
    rw [ite_eq_left (show 0 ≤ y by omega)]
    change wingValue H r x < outward H r y ↔ _
    unfold outward; split <;> omega

theorem bad_oriented {r : Nat} {H : Int → Int} {T e : Int}
    {a : Fin (2*r) → Int} (inj : Function.Injective a) (ok : WalkOK H r T)
    (he : 2*(r:Int) ≤ e ∧ e ≤ T) (rev : Bool)
    (cmp : ∀ i j : Fin (2*r), i < j →
      let t := if rev then e-i.val else e-(2*r : Nat)+j.val+1
      a i < a j ↔ H t - H (t-1) = 1) : ¬ IsGoodWindow a := by
  obtain ⟨⟨l,hl,hlt,hlo⟩,⟨u,hu,hut,hup⟩⟩ := ok.2 e he.1 he.2
  intro hg
  rcases hg with ha | hd
  · exact wing_excludes inj H e u rev ⟨by exact_mod_cast hu,hut,hup⟩
      (fun _ ht => ok.1 _ (by omega)) (fun i j h => (cmp i j h).mp) ha
  · apply wing_excludes inj (fun t => -H t) e l rev ⟨by exact_mod_cast hl,hlt,by change -H e < -H l; omega⟩
      (fun _ ht => (walk_neg ok).1 _ (by omega)) _ hd
    intro i j hij hdesc
    have notup := fun h => (Int.not_lt_of_ge (Int.le_of_lt hdesc)) ((cmp i j hij).mpr h)
    let t := if rev then e-i.val else e-(2*r : Nat)+j.val+1
    have ht : t ≤ T := by dsimp [t]; split <;> have := j.isLt <;> omega
    have d := ok.1 t ht
    change ¬ H t-H (t-1)=1 at notup
    change -H t - -H (t-1)=1
    omega

/-- Mirrored record wings give an avoiding sequence with quadratic leading
coefficient two. Coordinates are centered on the shared increasing block. -/
private theorem mirrored_wing_witness (r : Nat) (hr : 3 ≤ r) :
    ∃ a : Fin (2*(1+(r-2)*r-(r-1)/2)+2*r-1) → Int, IsAvoidingSeq r a ∧
      ∃ c : Int, ∀ i, a i = (i.val : Int) - c ∨ a i = -((i.val : Int) - c) := by
  obtain ⟨H,ok,core⟩ := wing_height r hr
  let L := 1+(r-2)*r-(r-1)/2
  let c : Int := L+(r:Int)-1
  let a (i : Fin (2*(1+(r-2)*r-(r-1)/2)+2*r-1)) := wingValue H r ((i.val : Int)-c)
  have inj : Function.Injective a := by
    intro i j h
    have eqp := wing_injective H r h
    apply Fin.ext
    change (i.val : Int)-c = j.val-c at eqp
    omega
  refine ⟨a, ⟨inj, ?_⟩, c, fun i => wing_magnitude H r ((i.val : Int)-c)⟩
  intro s hs
  let z : Int := (s : Int)-c
  let n : Nat := 2*r
  have hw : Function.Injective (window a r s hs) := by
    intro i j h
    have := congrArg Fin.val (inj h)
    apply Fin.ext; dsimp at this; omega
  have len : (L : Int) = (wingSteps r (r-2) : Int) := by
    have count := wingSteps_count r (r-2) (by omega) (by omega)
    dsimp [L]; omega
  have bound : s+2*r ≤ 2*L+2*r-1 := hs
  by_cases right : 1-(r:Int) ≤ z
  · let e := (r:Int)+z+n-1
    apply bad_oriented hw ok (e := e) ⟨by dsimp [e,n]; omega,by dsimp [e,z,c,n]; omega⟩ false
    intro i j hij
    have h := wing_comparison core (x := z+i.val) (y := z+j.val)
      (by omega) (by change i.val < j.val at hij; omega)
    change wingValue H r ((s+i.val : Nat)-c) < wingValue H r ((s+j.val : Nat)-c) ↔
      H (e-(2*r : Nat)+j.val+1)-H (e-(2*r : Nat)+j.val+1-1)=1
    rw [show ((s+i.val : Nat):Int)-c = z+i.val by dsimp [z]; omega,
      show ((s+j.val : Nat):Int)-c = z+j.val by dsimp [z]; omega,
      show e-(2*r : Nat)+j.val+1 = (r:Int)+(z+j.val) by dsimp [e,n]; omega]
    exact h
  · let e := (r:Int)-z
    apply bad_oriented hw ok (e := e) ⟨by dsimp [e]; omega, by dsimp [e,z,c]; omega⟩ true
    intro i j hij
    have hj := j.isLt
    have h := wing_comparison core (x := -(z+j.val)) (y := -(z+i.val))
      (by omega) (by change i.val < j.val at hij; omega)
    rw [wing_reflect,wing_reflect] at h
    change wingValue H r ((s+i.val : Nat)-c) < wingValue H r ((s+j.val : Nat)-c) ↔
      H (e-i.val)-H (e-i.val-1)=1
    rw [show ((s+i.val : Nat):Int)-c = z+i.val by dsimp [z]; omega,
      show ((s+j.val : Nat):Int)-c = z+j.val by dsimp [z]; omega,
      show e-i.val = (r:Int)+ -(z+i.val) by dsimp [e]; omega]
    omega

/-- The mirrored witness takes one of the two signed distances from a fixed center. -/
theorem general_lower_bound_signed_distance (r : Nat) (hr : 3 ≤ r) :
    ∃ a : Fin (2*r*r-3*r+3-r%2) → Int, IsAvoidingSeq r a ∧
      ∃ c : Int, ∀ i, a i = (i.val : Int) - c ∨ a i = -((i.val : Int) - c) := by
  have product : (r-2)*r + 2*r = r*r := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have large : r ≤ (r-2)*r := by
    simpa using Nat.mul_le_mul_right r (show 1 ≤ r-2 by omega)
  rw [Nat.mul_assoc,show 2*(r*r)-3*r+3-r%2 = 2*(1+(r-2)*r-(r-1)/2)+2*r-1 by omega]
  exact mirrored_wing_witness r hr

#print axioms general_lower_bound_signed_distance

/-- The threshold exceeds this witness length for every r ≥ 3. -/
theorem general_lower_bound (r : Nat) (hr : 3 ≤ r) :
    ∃ a : Fin (2*r*r-3*r+3-r%2) → Int, IsAvoidingSeq r a := by
  obtain ⟨a,h,_⟩ := general_lower_bound_signed_distance r hr
  exact ⟨a,h⟩

#print axioms general_lower_bound


/-- A fixed-point-free involution of the time positions, with one
common comparison direction on the earlier and later endpoints. -/
def PairInvolution {n : Nat} (rel : Int → Int → Prop) (a : Fin n → Int) :=
  ∃ m : Fin n → Fin n, ∀ i, m (m i) = i ∧ m i ≠ i ∧
    (i < m i → rel (a i) (a (m i)))

def pairedEdge {n : Nat} (rel : Int → Int → Prop) (a : Fin n → Int)
    (i j : Fin n) :=
  (i < j ∧ rel (a i) (a j)) ∨ (j < i ∧ rel (a j) (a i))

private theorem cover_partner {n : Nat} (rel : Int → Int → Prop) (a : Fin n → Int)
    (xs : List (Fin n)) (ord : xs.Pairwise (· > ·)) :
    Cover rel (xs.map a) ↔ ∃ m : Fin n → Fin n, ∀ i ∈ xs,
      m i ∈ xs ∧ m (m i) = i ∧ pairedEdge rel a i (m i) := by
  match xs with
  | [] => exact ⟨fun _ => ⟨id, by simp⟩, fun _ => .nil⟩
  | x :: xs =>
    have head := (List.pairwise_cons.mp ord).1
    have tail := (List.pairwise_cons.mp ord).2
    have nodup : xs.Nodup := tail.imp (fun h => (Fin.ne_of_lt h).symm)
    have removed (j : Fin xs.length) (i : Fin n) :
        i ∈ xs.eraseIdx j ↔ i ∈ xs ∧ i ≠ xs[j] := by
      rw [List.mem_eraseIdx_iff_getElem]
      constructor
      · rintro ⟨k,hk,ne,rfl⟩
        exact ⟨List.getElem_mem .., fun eq => ne (nodup.getElem_inj.mp eq)⟩
      · rintro ⟨mem,ne⟩
        obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mem
        exact ⟨k,hk,fun eq => ne (by simp [eq]),rfl⟩
    have ih (j : Fin xs.length) := cover_partner rel a (xs.eraseIdx j)
      (tail.sublist (List.eraseIdx_sublist ..))
    rw [List.map_cons,cover_cons_iff]
    constructor
    · rintro ⟨k,he,hc⟩
      let j : Fin xs.length := ⟨k.val,by simpa using k.isLt⟩
      have edge : rel (a xs[j]) (a x) := by simpa [j] using he
      rw [erase_map] at hc
      obtain ⟨m,hm⟩ := (ih j).mp hc
      let y := xs[j]
      have hy : y ∈ xs := List.getElem_mem ..
      have hyx := head y hy
      let f (i : Fin n) := if i = x then y else if i = y then x else m i
      refine ⟨f,?_⟩
      intro i hi
      have fx : f x = y := by simp [f]
      have fy : f y = x := by simp [f, Fin.ne_of_lt hyx]
      by_cases ix : i = x
      · subst i; rw [fx,fy]; exact ⟨List.mem_cons_of_mem _ hy,rfl,Or.inr ⟨hyx,edge⟩⟩
      by_cases iy : i = y
      · subst i; rw [fy,fx]; exact ⟨by simp,rfl,Or.inl ⟨hyx,edge⟩⟩
      have him : i ∈ xs.eraseIdx j := (removed j i).mpr
        ⟨(List.mem_cons.mp hi).resolve_left ix,iy⟩
      obtain ⟨mm,inv,ed⟩ := hm i him
      obtain ⟨mem,my⟩ := (removed j _).mp mm
      have mx := Fin.ne_of_lt (head _ mem)
      change m i ≠ y at my
      rw [show f i = m i by simp [f,ix,iy],show f (m i) = m (m i) by simp [f,mx,my]]
      exact ⟨List.mem_cons_of_mem _ mem,inv,ed⟩
    · rintro ⟨m,hm⟩
      obtain ⟨mem,inv,ed⟩ := hm x (by simp)
      have ne : m x ≠ x := by unfold pairedEdge at ed; grind
      have hx := (List.mem_cons.mp mem).resolve_left ne
      obtain ⟨k,hk,eqk⟩ := List.mem_iff_getElem.mp hx
      let j : Fin xs.length := ⟨k,hk⟩
      have eqj : xs[j] = m x := eqk
      refine ⟨⟨k, by simpa using hk⟩, ?_, ?_⟩
      · have hk' : k < (xs.map a).length := by simpa using hk
        change rel ((xs.map a)[k]) (a x)
        rw [List.getElem_map,eqk]
        have := head _ hx
        unfold pairedEdge at ed; grind
      · rw [erase_map]
        apply (ih j).mpr
        refine ⟨m,?_⟩
        intro i hi
        obtain ⟨memi,other⟩ := (removed j i).mp hi
        obtain ⟨memm,invi,ei⟩ := hm i (List.mem_cons_of_mem _ memi)
        refine ⟨(removed j _).mpr ⟨?_,?_⟩,invi,ei⟩
        · apply (List.mem_cons.mp memm).resolve_left
          intro h; rw [h] at invi; exact other (eqj.trans invi).symm
        · intro h; rw [h,eqj,inv] at invi
          exact (Fin.ne_of_lt (head _ memi)) invi.symm
termination_by xs.length
decreasing_by simp [List.length_eraseIdx]; omega

theorem cover_iff_pairInvolution {n : Nat} (rel : Int → Int → Prop) (a : Fin n → Int) :
    Cover rel (List.ofFn a).reverse ↔ PairInvolution rel a := by
  let xs := (List.finRange n).reverse
  have ord : xs.Pairwise (· > ·) := by
    rw [List.pairwise_reverse,List.pairwise_iff_getElem]
    intro i j hi hj h; simpa [List.finRange,List.getElem_ofFn,Fin.lt_def] using h
  have eqs : xs.map a = (List.ofFn a).reverse := by
    simp [xs,List.finRange,List.map_reverse,List.map_ofFn,Function.comp_def]
  rw [← eqs,cover_partner rel a xs ord]
  have mem (i : Fin n) : i ∈ xs := by simp [xs]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,fun i => ?_⟩
    obtain ⟨_,inv,he⟩ := hm i (mem i)
    unfold pairedEdge at he; grind
  · rintro ⟨m,hm⟩
    refine ⟨m,fun i _ => ⟨mem _,(hm i).1,?_⟩⟩
    have h := hm i
    have hh := hm (m i)
    unfold pairedEdge; grind [Fin.lt_def,Fin.ext_iff]

theorem good_iff_pairInvolution {r : Nat} (a : Fin (2*r) → Int) :
    IsGoodWindow a ↔ PairInvolution (· < ·) a ∨ PairInvolution (· > ·) a :=
  or_congr (cover_iff_pairInvolution _ a) (cover_iff_pairInvolution _ a)

#print axioms cover_iff_pairInvolution
#print axioms good_iff_pairInvolution


/-- Certificate data on a finite point set. Each marked point represents
a distinct odd box. The strict Tutte deficit is part of the input. -/
structure ChainBarrier (points : List (Int × Int)) where
  box : Nat → (Int × Int) → Prop
  deleted : List (Int × Int)
  marked : List (Int × Int)
  owner : (Int × Int) → Nat
  inside : ∀ p ∈ marked, p ∈ points ∧ box (owner p) p
  outside : ∀ p ∈ points, (∀ i, ¬box i p) → p ∈ deleted
  distinct : (marked.map owner).Nodup
  deficit : deleted.length + 2 ≤ marked.length

def BoxesMeet {points} (R Q : ChainBarrier points) (i j : Nat) :=
  ∃ p, R.box i p ∧ Q.box j p

private theorem center_gap {points} (R Q : ChainBarrier points) (t : Nat)
    (center : ∀ i j, BoxesMeet R Q i j → i = t) : R.deleted.length < Q.deleted.length := by
  have sub : R.marked.map R.owner ⊆ t :: Q.deleted.map R.owner := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    by_cases he : R.owner p = t
    · simp [he]
    · apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      have h := R.inside p hp
      exact ⟨p,Q.outside p h.1 (fun j hj => he (center _ j ⟨p,h.2,hj⟩)),rfl⟩
  have count := R.distinct.length_le_of_subset sub
  have diff := R.deficit
  simp only [List.length_map,List.length_cons] at count
  omega

/-- All intersections share a unique central box, at least two opposite
boxes meet it, and the opposite certificate deletes strictly more points. -/
theorem dual_chain_star {points} (R Q : ChainBarrier points)
    (down : ∀ i j p q, i < j → R.box i p → R.box j q → p.1 < q.1 ∧ q.2 < p.2)
    (up : ∀ i j p q, i < j → Q.box i p → Q.box j q → p.1 < q.1 ∧ p.2 < q.2) :
    (∃ t u v, u ≠ v ∧ BoxesMeet R Q t u ∧ BoxesMeet R Q t v ∧
      (∀ i j, BoxesMeet R Q i j → i = t) ∧ R.deleted.length < Q.deleted.length) ∨
    (∃ t u v, u ≠ v ∧ BoxesMeet R Q u t ∧ BoxesMeet R Q v t ∧
      (∀ i j, BoxesMeet R Q i j → j = t) ∧ Q.deleted.length < R.deleted.length) := by
  have aligned {i j k l} (a : BoxesMeet R Q i j) (b : BoxesMeet R Q k l) : i=k ∨ j=l := by
    obtain ⟨p,hp,hq⟩ := a
    obtain ⟨q,hp',hq'⟩ := b
    have r₁ := fun h => down i k p q h hp hp'
    have r₂ := fun h => down k i q p h hp' hp
    have q₁ := fun h => up j l p q h hq hq'
    have q₂ := fun h => up l j q p h hq' hq
    omega
  have colgap (t) (h : ∀ i j, BoxesMeet R Q i j → j=t) :=
    center_gap Q R t (fun i j ⟨p,hq,hr⟩ => h j i ⟨p,hr,hq⟩)
  have someHit : ∃ i j, BoxesMeet R Q i j := by
    apply Classical.byContradiction
    intro hempty
    have := center_gap R Q 0 (fun i j h => False.elim (hempty ⟨i,j,h⟩))
    have := colgap 0 (fun i j h => False.elim (hempty ⟨i,j,h⟩))
    omega
  obtain ⟨i,j,h⟩ := someHit
  by_cases row : ∀ k l, BoxesMeet R Q k l → k=i
  · have gap := center_gap R Q i row
    have second : ∃ l, l ≠ j ∧ BoxesMeet R Q i l := by
      apply Classical.byContradiction
      intro hn
      have opp := colgap j (by grind)
      omega
    obtain ⟨l,hl,he⟩ := second
    exact Or.inl ⟨i,l,j,hl,he,h,row,gap⟩
  · have second : ∃ k, k ≠ i ∧ BoxesMeet R Q k j := by grind
    obtain ⟨k,hk,he⟩ := second
    have col : ∀ a b, BoxesMeet R Q a b → b=j := by
      intro a b hb
      have := aligned hb h
      have := aligned hb he
      grind
    exact Or.inr ⟨j,k,i,hk,he,h,col,colgap j col⟩

#print axioms dual_chain_star


private def bulge (i : Fin 10) : Int := #[0,1,2,7,6,5,4,3,9,8][i.val]!

/-- Three consecutive avoiding windows with widths 7, 8, 7. -/
theorem span_bulge :
    ∃ a : Fin 10 → Int, IsAvoidingSeq 4 a ∧
      (List.ofFn fun s : Fin 3 =>
        let xs := List.ofFn (window a 4 s.val (by omega))
        xs.max?.getD 0 - xs.min?.getD 0) = [7,8,7] := by
  refine ⟨bulge,?_,by decide +kernel⟩
  apply avoiding_of_test <;> decide +kernel

#print axioms span_bulge

#print axioms bad_oriented
#print axioms wingSteps_count
#print axioms wing_height
end TightPairings
