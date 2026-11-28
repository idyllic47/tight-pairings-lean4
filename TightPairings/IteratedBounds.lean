import TightPairings.Core

namespace TightPairings

private theorem image_count {α β : Type} {A : List α} {B : List β} (f : α → β)
    (nd : A.Nodup) (inj : ∀ i ∈ A, ∀ j ∈ A, f i = f j → i = j)
    (lands : ∀ i ∈ A, f i ∈ B) : A.length ≤ B.length := by
  have nd' : (A.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact nd.imp_of_mem (by grind)
  have sub : A.map f ⊆ B := by grind
  simpa using nd'.length_le_of_subset sub

private theorem partners {n : Nat} {rel : Int → Int → Prop} {a : Fin n → Int}
    (h : PairInvolution rel a) : ∃ m : Fin n → Fin n, Function.Injective m ∧
      ∀ i, m (m i) = i ∧ pairedEdge rel a i (m i) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m, fun i j eq => by simpa only [(hm i).1,(hm j).1] using congrArg m eq, ?_⟩
  intro i
  refine ⟨(hm i).1, ?_⟩
  by_cases lt : i < m i
  · exact Or.inl ⟨lt,(hm i).2.2 lt⟩
  · have ne := (hm i).2.1
    have gt : m i < i := by omega
    have h := (hm (m i)).2.2
    rw [(hm i).1] at h
    exact Or.inr ⟨gt,h gt⟩

variable {n : Nat} {rel : Int → Int → Prop} {a : Fin n → Int}

theorem no_pairInvolution_of_small_partners (A B : List (Fin n)) (nd : A.Nodup)
    (neighbors : ∀ i ∈ A, ∀ j, pairedEdge rel a i j → j ∈ B)
    (small : B.length < A.length) : ¬ PairInvolution rel a := by
  intro h
  obtain ⟨m,inj,hm⟩ := partners h
  have := image_count m nd (fun _ _ _ _ e => inj e) (fun i hi => neighbors i hi _ (hm i).2)
  omega

theorem no_pairInvolution_of_isolated (i : Fin n)
    (isolated : ∀ j, ¬ pairedEdge rel a i j) : ¬ PairInvolution rel a :=
  fun h => by obtain ⟨m,_,hm⟩ := partners h; exact isolated _ (hm i).2

private theorem filter_partition {α} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h] <;> omega

theorem no_pairInvolution_of_independent_gt_half {r : Nat} {v : Fin (2*r) → Int}
    (A : List (Fin (2*r))) (nd : A.Nodup) (large : r < A.length)
    (indep : ∀ i ∈ A, ∀ j ∈ A, ¬ pairedEdge rel v i j) : ¬ PairInvolution rel v := by
  let all := List.finRange (2*r)
  let p := fun i => decide (i ∈ A)
  apply no_pairInvolution_of_small_partners A (all.filter fun i => !(p i)) nd
  · intro i hi j edge
    simpa [all,p] using (show j ∉ A from fun hj => indep i hi j hj edge)
  · have h := filter_partition p all
    have le := image_count id (B := all.filter p) nd (by simp) (by simp [all,p])
    have size : all.length = 2*r := by simp [all]
    rw [size] at h
    omega

theorem no_pairInvolution_of_odd_components {k : Nat} (label : Fin n → Option (Fin k))
    (odd : List (Fin k)) (nd : odd.Nodup)
    (parity : ∀ c ∈ odd, ((List.finRange n).filter fun i => label i == some c).length % 2 = 1)
    (separate : ∀ i j c d, pairedEdge rel a i j → label i = some c → label j = some d → c = d)
    (deficit : ((List.finRange n).filter fun i => (label i).isNone).length < odd.length) :
    ¬ PairInvolution rel a := by
  classical
  intro h
  obtain ⟨m,inj,hm⟩ := partners h
  have escapes (c) (hc : c ∈ odd) : ∃ i, label i = some c ∧ label (m i) = none := by
    apply Classical.byContradiction
    intro no
    have closed (i) (hi : label i = some c) : label (m i) = some c := by
      cases he : label (m i) with
      | none => exact False.elim (no ⟨i,hi,he⟩)
      | some d => rw [separate _ _ _ _ (hm i).2 hi he]
    let C := (List.finRange n).filter fun i => label i == some c
    let p := fun i => decide (i < m i)
    have ndC : C.Nodup := (List.nodup_finRange n).sublist (List.filter_sublist ..)
    have flip (i) : p (m i) = !(p i) := by
      have edge := (hm i).2
      simp only [p,(hm i).1]
      unfold pairedEdge at edge
      rcases edge with hh | hh <;> grind
    have mem (i) (hi : i ∈ C) : m i ∈ C := by simpa [C] using closed i (by simpa [C] using hi)
    have le := image_count m (B := C.filter fun i => !(p i))
      (ndC.sublist (List.filter_sublist (p := p))) (fun _ _ _ _ e => inj e)
      (by intro i hi; simp only [List.mem_filter] at hi ⊢; simp [mem i hi.1,flip,hi.2])
    have ge := image_count m (B := C.filter p)
      (ndC.sublist (List.filter_sublist (p := fun i => !(p i)))) (fun _ _ _ _ e => inj e)
      (by intro i hi; simp only [List.mem_filter] at hi ⊢; exact ⟨mem i hi.1,by rw [flip]; exact hi.2⟩)
    have hp : C.length % 2 = 1 := parity c hc
    have := filter_partition p C
    omega
  by_cases empty : odd = []
  · simp [empty] at deficit
  obtain ⟨c',hc'⟩ := List.exists_mem_of_ne_nil odd empty
  let v (c : Fin k) := if h : c ∈ odd then (escapes c h).choose else (escapes c' hc').choose
  have spec (c) (hc : c ∈ odd) : label (v c) = some c ∧ label (m (v c)) = none := by
    simpa [v,hc] using (escapes c hc).choose_spec
  have le := image_count (fun c => m (v c)) (B := (List.finRange n).filter fun i => (label i).isNone) nd
    (by intro i hi j hj eq; have := congrArg label (inj eq); simpa [(spec i hi).1,(spec j hj).1] using this)
    (by intro c hc; simp [(spec c hc).2])
  omega

theorem no_cover_iff_no_pairInvolution (rel : Int → Int → Prop) (a : Fin n → Int) :
    (¬ Cover rel (List.ofFn a).reverse) ↔ ¬ PairInvolution rel a :=
  not_congr (cover_iff_pairInvolution rel a)

private theorem pair_transport {b : Fin n → Int} {R : Int → Int → Prop}
    (f : Fin n → Fin n) (ff : ∀ i, f (f i) = i)
    (edge : ∀ i j, pairedEdge rel a i j → pairedEdge R b (f i) (f j))
    (h : PairInvolution rel a) : PairInvolution R b := by
  obtain ⟨m,_,hm⟩ := partners h
  refine ⟨fun i => f (m (f i)),fun i => ?_⟩
  have e := edge _ _ (hm (f i)).2
  rw [ff] at e
  simp only [ff,(hm _).1]
  unfold pairedEdge at e
  rcases e with h | h <;> grind

private theorem avoiding_transfer {b : Fin n → Int} {r : Nat} (ha : IsAvoidingSeq r a)
    (inj : Function.Injective b)
    (windows : ∀ s (hs : s+2*r ≤ n), IsGoodWindow (window b r s hs) →
      ∃ t, ∃ ht : t+2*r ≤ n, IsGoodWindow (window a r t ht)) : IsAvoidingSeq r b := by
  refine ⟨inj,fun s hs hg => ?_⟩
  obtain ⟨t,ht,h⟩ := windows s hs hg
  exact ha.2 t ht h

theorem avoiding_orderIso {b : Fin n → Int} {r : Nat}
    (ord : ∀ i j, a i < a j ↔ b i < b j) (ha : IsAvoidingSeq r a) : IsAvoidingSeq r b := by
  apply avoiding_transfer ha
  · intro i j eq
    apply ha.1
    have := ord i j
    have := ord j i
    omega
  · intro s hs hg
    refine ⟨s,hs,?_⟩
    rw [good_iff_pairInvolution] at hg ⊢
    rcases hg with h | h
    · exact .inl (pair_transport id (fun _ => rfl) (by
        unfold pairedEdge window; simp only [id_eq]; intro i j; rw [ord,ord]; exact id) h)
    · exact .inr (pair_transport id (fun _ => rfl) (by
        unfold pairedEdge window; simp only [id_eq,gt_iff_lt]; intro i j; rw [ord,ord]; exact id) h)

theorem avoiding_neg {r : Nat} (ha : IsAvoidingSeq r a) : IsAvoidingSeq r (fun i => -a i) := by
  apply avoiding_transfer ha (fun _ _ eq => ha.1 (by simpa using eq))
  intro s hs hg
  refine ⟨s,hs,?_⟩
  rw [good_iff_pairInvolution] at hg ⊢
  rcases hg with h | h
  · exact .inr (pair_transport id (fun _ => rfl) (by simp [pairedEdge,window]) h)
  · exact .inl (pair_transport id (fun _ => rfl) (by simp [pairedEdge,window]) h)

theorem avoiding_rev_neg {r : Nat} (ha : IsAvoidingSeq r a) :
    IsAvoidingSeq r (fun i => -a i.rev) := by
  apply avoiding_transfer ha
  · intro i j eq
    exact Fin.rev_inj.mp (ha.1 (by simpa using eq))
  · intro s hs hg
    let t := n-s-2*r
    have ht : t+2*r ≤ n := by dsimp [t]; omega
    let b := window (fun i => -a i.rev) r s hs
    let v := window a r t ht
    have val (i : Fin (2*r)) : b i = -v i.rev := by
      dsimp only [b,v,window]
      congr 2
      apply Fin.ext
      simp [Fin.rev, t]; omega
    refine ⟨t,ht,?_⟩
    change IsGoodWindow b at hg
    change IsGoodWindow v
    rw [good_iff_pairInvolution] at hg ⊢
    rcases hg with h | h
    · exact .inl (pair_transport Fin.rev Fin.rev_rev (by
        intro i j; simp [pairedEdge,val,or_comm]) h)
    · exact .inr (pair_transport Fin.rev Fin.rev_rev (by
        intro i j; simp [pairedEdge,val,or_comm,gt_iff_lt]) h)

/- The low nibble names the component of position zero. Zero marks a
deleted vertex. Components numbered 1 through t are the marked odd ones. -/
private def component (code pos : Nat) : Option (Fin 16) :=
  let k := (code >>> (4*pos)) % 16
  if k = 0 then none else some ⟨k,Nat.mod_lt _ (by decide)⟩

private def marked (t : Nat) := (List.finRange 16).filter fun c => c.val < t

private def labels (code pos : Nat) : Option (Fin 16) :=
  (component code pos).map fun c => ⟨c.val-1,by have := c.isLt; omega⟩

private def validCert {r : Nat} (v : Fin (2*r) → Int) (up : Bool) (code t : Nat) : Bool :=
  let lab (i : Fin (2*r)) := labels code i.val
  let all := List.finRange (2*r)
  (marked t).all (fun c => (all.filter fun i => lab i == some c).length % 2 == 1) &&
    ((all.filter fun i => (lab i).isNone).length < (marked t).length) &&
    all.all fun i => all.all fun j =>
      !(decide (i < j) && (if up then decide (v i < v j) else decide (v i > v j)) &&
        (lab i).isSome && (lab j).isSome) || (lab i == lab j)

private theorem cert_sound {r : Nat} (v : Fin (2*r) → Int) (up : Bool) (code t : Nat)
    (h : validCert v up code t = true) :
    ¬ PairInvolution (fun x y => if up then x < y else x > y) v := by
  simp only [validCert,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,
    decide_eq_true_eq,beq_iff_eq] at h
  apply no_pairInvolution_of_odd_components (fun i => labels code i.val) (marked t)
    ((List.nodup_finRange 16).sublist List.filter_sublist) h.1.1 _ h.1.2
  intro i j c d edge li lj
  have test := h.2 i j
  have back := h.2 j i
  rcases edge with ⟨lt,e⟩ | ⟨lt,e⟩ <;> cases up <;> simp_all <;> omega

private theorem certified_avoids {r N : Nat} (v : Fin N → Int)
    (cert : Nat → Bool → Nat × Nat)
    (inj : ∀ i j, v i = v j → i = j)
    (ok : ∀ s : Fin (N+1-2*r), ∀ hs : s.val+2*r ≤ N, ∀ up : Bool,
      validCert (window v r s.val hs) up (cert s.val up).1 (cert s.val up).2 = true) :
    IsAvoidingSeq r v := by
  refine ⟨inj,fun s hs h => ?_⟩
  have bad (up : Bool) := cert_sound _ up _ _ (ok ⟨s,by omega⟩ hs up)
  rcases (good_iff_pairInvolution _).mp h with h | h
  · exact bad true h
  · exact bad false h
def wingLength (r : Nat) := 1+(r-2)*r-(r-1)/2

private def terminal {M : Nat} (r : Nat) (c : Fin M → Int) :=
  ∀ i j, M ≤ i.val+r+1 → i < j → c i < c j

private theorem bound_values {M : Nat} (c : Fin M → Int) :
    ∃ B : Int, 0 ≤ B ∧ ∀ i, -B ≤ c i ∧ c i ≤ B := by
  let xs := List.ofFn fun i => (c i).natAbs
  refine ⟨(xs.sum : Nat),by omega,fun i => ?_⟩
  have mem : (c i).natAbs ∈ xs := List.mem_ofFn.mpr ⟨i,rfl⟩
  have entry (x : Nat) (ys : List Nat) (h : x ∈ ys) : x ≤ ys.sum := by
    induction ys with
    | nil => simp at h
    | cons y ys ih => simp at h ⊢; rcases h with rfl | h <;> grind
  have le := entry _ _ mem
  cases eq : c i with
  | ofNat k => change -↑xs.sum ≤ (k : Int) ∧ (k : Int) ≤ ↑xs.sum; simp [eq] at le; omega
  | negSucc k => simp [eq] at le; omega

private theorem no_desc_run {r : Nat} {v : Fin (2*r) → Int} (start : Nat)
    (fits : start+r+1 ≤ 2*r)
    (inc : ∀ i j : Fin (2*r), start ≤ i.val → j.val ≤ start+r → i < j → v i < v j) :
    ¬ PairInvolution (· > ·) v := by
  let f (i : Fin (r+1)) : Fin (2*r) := ⟨start+i.val,by omega⟩
  let A := (List.finRange (r+1)).map f
  apply no_pairInvolution_of_independent_gt_half A
  · apply List.Pairwise.map _ _ (List.nodup_finRange _)
    intro i j ne eq
    apply ne
    have := congrArg Fin.val eq
    apply Fin.ext
    dsimp [f] at this; omega
  · simp [A]
  · intro i hi j hj
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hj
    intro e
    rcases e with ⟨lt,gt⟩ | ⟨lt,gt⟩
    all_goals
      have h := inc _ _ (by dsimp [f]; omega) (by dsimp [f]; omega) lt
      omega

/-- Each position from start onward sets a new strict maximum or minimum. -/
def RecordTail {N : Nat} (start : Nat) (b : Fin N → Int) :=
  ∀ j, start ≤ j.val → (∀ i, i < j → b i < b j) ∨ (∀ i, i < j → b j < b i)

private theorem records_neg {N start : Nat} {b : Fin N → Int} (h : RecordTail start b) :
    RecordTail start (fun i => -b i) := by
  intro j hj
  rcases h j hj with high | low
  · exact .inr (fun i hi => Int.neg_lt_neg (high i hi))
  · exact .inl (fun i hi => Int.neg_lt_neg (low i hi))

private theorem right_wing {r M : Nat} (hr : 3 ≤ r) (_size : 2*r-1 ≤ M)
    (c : Fin M → Int) (avoids : IsAvoidingSeq r c) (run : terminal r c) :
    ∃ b : Fin (M+wingLength r) → Int, IsAvoidingSeq r b ∧
      (∀ i : Fin M, b ⟨i.val,by omega⟩ = c i) ∧ RecordTail M b := by
  obtain ⟨B,B0,bound⟩ := bound_values c
  obtain ⟨H,ok,initial⟩ := wing_height r hr
  have count := wingSteps_count r (r-2) (by omega) (by omega)
  have eqL : wingSteps r (r-2) = wingLength r := by
    unfold wingLength
    by_cases h : r%2=0 <;> omega
  let time (x : Nat) := 2*(r:Int) + x - M
  let signed (x : Nat) := if H (time x)-H (time x-1) = 1 then B+x+1 else -(B+x+1)
  let b (i : Fin (M+wingLength r)) := if h : i.val < M then c ⟨i.val,h⟩ else signed i.val
  have agree (i : Fin M) : b ⟨i.val,by omega⟩ = c i := by simp [b,i.isLt]
  have inj : Function.Injective b := by
    intro i j eq
    dsimp [b] at eq
    split at eq <;> split at eq
    · exact Fin.ext (congrArg (Fin.val (n := M)) (avoids.1 eq))
    · rename_i hi hj
      have := bound ⟨i.val,hi⟩
      unfold signed at eq; split at eq <;> omega
    · rename_i hi hj
      have := bound ⟨j.val,hj⟩
      unfold signed at eq; split at eq <;> omega
    · apply Fin.ext
      unfold signed at eq; repeat' split at eq
      all_goals omega
  have records : RecordTail M b := by
    intro j hj
    have mag (i : Fin (M+wingLength r)) : -(B+i.val+1) ≤ b i ∧ b i ≤ B+i.val+1 := by
      dsimp [b]; split
      · rename_i h; have := bound ⟨i.val,h⟩; omega
      · dsimp [signed]; split <;> omega
    have ends : b j = B+j.val+1 ∨ b j = -(B+j.val+1) := by
      simp only [b,Nat.not_lt.mpr hj,dite_false,signed]; split <;> simp
    rcases ends with eq | eq
    · left; intro i lt; have := mag i; omega
    · right; intro i lt; have := mag i; omega
  refine ⟨b,⟨inj,?_⟩,agree,records⟩
  intro s hs hg
  by_cases core : s+2*r ≤ M
  · apply avoids.2 s core
    have eq : window b r s hs = window c r s core := by
      funext i; exact agree ⟨s+i.val,by omega⟩
    rwa [eq] at hg
  let e := time (s+2*r-1)
  let v := window b r s hs
  let ideal (i : Fin (2*r)) := signed (s+i.val)
  have coreStep (x : Nat) (hx : x < M) : H (time x)-H (time x-1) = 1 := by
    rw [initial _ (by dsimp [time]; omega),initial _ (by dsimp [time]; omega)]
    omega
  have cmp (i j : Fin (2*r)) (lt : i < j) :
      ideal i < ideal j ↔ H (time (s+j.val))-H (time (s+j.val)-1) = 1 := by
    dsimp [ideal,signed]
    split <;> split <;> omega
  have idealInj : Function.Injective ideal := by
    intro i j eq; apply Fin.ext
    dsimp [ideal,signed] at eq; repeat' split at eq
    all_goals omega
  have bad := bad_oriented idealInj ok (e := e) (by dsimp [e,time]; rw [eqL]; omega) false (by
    intro i j lt
    have eq : e - ((2*r : Nat) : Int) + j.val + 1 = time (s+j.val) := by
      dsimp [e,time]; omega
    simpa only [Bool.false_eq_true,ite_false,eq] using cmp i j lt)
  have external (i j : Fin (2*r)) (lt : i < j) (hj : M ≤ s+j.val) :
      v i < v j ↔ ideal i < ideal j := by
    by_cases hi : s+i.val < M
    · have bounds := bound ⟨s+i.val,hi⟩
      have hj' : ¬ s+j.val < M := by omega
      change b ⟨s+i.val,_⟩ < b ⟨s+j.val,_⟩ ↔ _
      simp only [b,hi,hj',dite_true,dite_false,ideal,signed,coreStep _ hi,ite_true]
      split <;> omega
    · simp [v,window,b,hi,Nat.not_lt.mpr hj,ideal]
  have asc (i j : Fin (2*r)) (lt : i < j) (h : v i < v j) : ideal i < ideal j := by
    by_cases hj : s+j.val < M
    · exact (cmp i j lt).mpr (coreStep _ hj)
    · exact (external i j lt (by omega)).mp h
  rcases (good_iff_pairInvolution _).mp hg with up | down
  · apply bad ((good_iff_pairInvolution _).mpr (.inl ?_))
    exact pair_transport id (fun _ => rfl) (by
      intro i j; rintro (⟨lt,h⟩ | ⟨lt,h⟩)
      · exact Or.inl ⟨lt,asc _ _ lt h⟩
      · exact Or.inr ⟨lt,asc _ _ lt h⟩) up
  · by_cases far : s+r+1 < M
    · apply no_desc_run (v := v) (M-(r+1)-s) (by omega) _ down
      intro i j hi hj lt
      have tj : s+j.val < M := by omega
      have ti : s+i.val < M := by omega
      simp [v,window,b,ti,tj]
      exact run _ _ (by dsimp; omega) (by change s+i.val < s+j.val; omega)
    · have desc (i j : Fin (2*r)) (lt : i < j) (h : v j < v i) : ideal j < ideal i := by
        by_cases hj : s+j.val < M
        · have hi : s+i.val < M := by omega
          have opp := run ⟨s+i.val,hi⟩ ⟨s+j.val,hj⟩ (by dsimp; omega)
            (by change s+i.val < s+j.val; omega)
          simp [v,window,b,hi,hj] at h
          omega
        · have := external i j lt (by omega)
          have ne : ideal i ≠ ideal j := fun eq => Fin.ne_of_lt lt (idealInj eq)
          omega
      apply bad ((good_iff_pairInvolution _).mpr (.inr ?_))
      exact pair_transport id (fun _ => rfl) (by
        intro i j; rintro (⟨lt,h⟩ | ⟨lt,h⟩)
        · exact Or.inl ⟨lt,desc _ _ lt h⟩
        · exact Or.inr ⟨lt,desc _ _ lt h⟩) down

def TerminalRun {M : Nat} (r : Nat) (c : Fin M → Int) :=
  (∀ i j, M ≤ i.val+r+1 → i < j → c i < c j) ∨
  (∀ i j, M ≤ i.val+r+1 → i < j → c j < c i)

def InitialRun {M : Nat} (r : Nat) (c : Fin M → Int) :=
  (∀ i j, j.val ≤ r → i < j → c i < c j) ∨
  (∀ i j, j.val ≤ r → i < j → c j < c i)

private theorem avoiding_cast {r u v : Nat} (len : u = v) {a : Fin u → Int}
    (av : IsAvoidingSeq r a) : IsAvoidingSeq r (fun i : Fin v => a (i.cast len.symm)) := by
  cases len; exact av

private theorem extend_terminal {r M : Nat} (hr : 3 ≤ r) (size : 2*r-1 ≤ M)
    (c : Fin M → Int) (av : IsAvoidingSeq r c) (run : TerminalRun r c) :
    ∃ b : Fin (M+wingLength r) → Int, IsAvoidingSeq r b ∧
      (∀ i : Fin M, b ⟨i.val,by omega⟩ = c i) ∧ RecordTail M b := by
  rcases run with inc | dec
  · exact right_wing hr size c av inc
  · obtain ⟨b,h,eq,rec'⟩ := right_wing hr size _ (avoiding_neg av)
      (fun i j hi lt => Int.neg_lt_neg (dec i j hi lt))
    exact ⟨_,avoiding_neg h,(fun i => by simp [eq i]),records_neg rec'⟩

theorem attach_wings_avoids {r M : Nat} (hr : 3 ≤ r) (size : 2*r-1 ≤ M)
    (c : Fin M → Int) (av : IsAvoidingSeq r c) (left : InitialRun r c) (right : TerminalRun r c) :
    ∃ w : Fin (M+2*wingLength r) → Int, IsAvoidingSeq r w ∧
      (∀ i : Fin M, w ⟨wingLength r+i.val,by omega⟩ = c i) ∧
      RecordTail M (fun i : Fin (M+wingLength r) => w ⟨wingLength r+i.val,by omega⟩) ∧
      RecordTail (M+wingLength r) (fun i => w i.rev) := by
  obtain ⟨b,hb,agree,br⟩ := extend_terminal hr size c av right
  let rev (i : Fin (M+wingLength r)) := -b i.rev
  have val (i : Fin (M+wingLength r)) (hi : i.rev.val < M) :
      rev i = -c ⟨i.rev.val,hi⟩ := congrArg Neg.neg (agree ⟨i.rev.val,hi⟩)
  have term : TerminalRun r rev := by
    rcases left with h | h
    · left
      intro i j hi lt
      have ord := Fin.rev_lt_rev.mpr lt
      have bound : i.rev.val ≤ r := by simp [Fin.rev]; omega
      rw [val i (by omega),val j (by omega)]
      exact Int.neg_lt_neg (h _ _ bound ord)
    · right
      intro i j hi lt
      have ord := Fin.rev_lt_rev.mpr lt
      have bound : i.rev.val ≤ r := by simp [Fin.rev]; omega
      rw [val i (by omega),val j (by omega)]
      exact Int.neg_lt_neg (h _ _ bound ord)
  obtain ⟨z,hz,eq,zr⟩ := extend_terminal hr (by omega) rev (avoiding_rev_neg hb) term
  have hav := avoiding_rev_neg hz
  have len : M+wingLength r+wingLength r = M+2*wingLength r := by omega
  let w (i : Fin (M+2*wingLength r)) := -z (i.cast len.symm).rev
  have embed (i : Fin (M+wingLength r)) : w ⟨wingLength r+i.val,by omega⟩ = b i := by
    let j : Fin (M+wingLength r) := ⟨M+wingLength r-1-i.val,by omega⟩
    have he : (Fin.rev ((⟨wingLength r+i.val,by omega⟩ : Fin (M+2*wingLength r)).cast len.symm)) =
        (⟨j.val,by omega⟩ : Fin (M+wingLength r+wingLength r)) := by
      apply Fin.ext; simp [Fin.rev,j]; omega
    have hj : j.rev = i := by apply Fin.ext; simp [Fin.rev,j]; omega
    simp only [w,he,eq,rev,hj,Int.neg_neg]
  refine ⟨w,avoiding_cast len hav,fun i => (embed ⟨i.val,by omega⟩).trans (agree i),?_,?_⟩
  · simpa only [embed] using br
  · have zz := records_neg zr
    have val' (i : Fin (M+2*wingLength r)) : w i.rev = -z (i.cast len.symm) := by
      have e : (i.rev.cast len.symm).rev = i.cast len.symm := by
        apply Fin.ext; simp [Fin.rev]; omega
      exact congrArg (fun x => -z x) e
    intro j hj
    rcases zz (j.cast len.symm) hj with high | low
    · exact .inl (fun i lt => by simp only [val']; exact high _ lt)
    · exact .inr (fun i lt => by simp only [val']; exact low _ lt)

/-- The piecewise affine potentials below integrate block weights. For a
    selected set of blocks A, use 1 on its possible partners and subtract 1
    on A. Every edge has nonnegative total weight, so a cover forces the
    potential at the end of the window to exceed or equal its starting value. -/
private theorem potential_mono {r N : Nat} (s : Nat) (hs : s+2*r ≤ N)
    (word : Fin N → Int) (inj : Function.Injective word) (P : Int → Int) (weight : Int → Int)
    (slope : ∀ x : Int, 0 ≤ x → x < N → P (x+1)-P x = weight x)
    (edge : ∀ i j : Fin N, i < j → rel (word i) (word j) → 0 ≤ weight i.val + weight j.val)
    (h : Cover rel (List.ofFn (window word r s hs)).reverse) :
    P s ≤ P ((s : Int)+2*r) := by
  have hi : Function.Injective (window word r s hs) := by
    intro i j eq
    have e := congrArg (Fin.val (n := N)) (inj eq)
    apply Fin.ext; change s+i.val = s+j.val at e; omega
  have result := cover_increment hi (fun x => P ((s:Int)+x)) (by
    intro i j lt allowed
    have he := edge ⟨s+i.val,by omega⟩ ⟨s+j.val,by omega⟩ (by change s+i.val<s+j.val; omega) allowed
    simp only [Int.natCast_add,Int.cast_ofNat_Int] at *
    rw [← Int.add_assoc,← Int.add_assoc,slope _ (by omega) (by omega),slope _ (by omega) (by omega)]
    exact he) h
  simpa using result

/- Split interval tests one at a time. Arithmetic closes inconsistent intervals
   and proves the affine comparisons within each surviving interval. -/
local macro "intervals" : tactic => `(tactic|
  repeat' first | omega | split at *)

/-- A, B, C, D, E in time order with A < D < C < B < E in value. -/
def fiveBlockValue (r d x : Int) :=
    if x < r - d then x else
    if x < r + 1 then x + 23*r + d else
    if x < 3*r - 2*d - 2 then -x + 17*r + 1 else
    if x < 3*r - d - 1 then x + 5*r + 2*d + 2 else
    x + 29*r + d + 1

set_option maxHeartbeats 0 in
private theorem fiveCore (r d : Nat) (hd : 4 ≤ d) (hr : 2*d+1 ≤ r) :
    IsAvoidingSeq r (fun i : Fin (4*r-2*d-1) => fiveBlockValue r d i.val) := by
  let word (i : Fin (4*r-2*d-1)) := fiveBlockValue r d i.val
  have size : ((4*r-2*d-1 : Nat) : Int) = 4*r - 2*d - 1 := by omega
  have inj : Function.Injective word := by
    intro i j eq
    apply Fin.ext
    dsimp [word,fiveBlockValue] at eq
    intervals
  refine ⟨inj,fun s hs hg => ?_⟩
  change IsGoodWindow (window word r s hs) at hg
  rcases hg with up | down
  · let P0 (x : Int) :=
        if x < (r:Int) - (d:Int) then x else
        if x < (r:Int) + 1 then (r:Int) - (d:Int) else
        if x < 3*(r:Int) - 2*(d:Int) - 2 then -x + 2*(r:Int) - (d:Int) + 1 else
        if x < 3*(r:Int) - (d:Int) - 1 then -(r:Int) + (d:Int) + 3 else
        x - 4*(r:Int) + 2*(d:Int) + 4
    have h0 := potential_mono s hs word inj P0
      (fun x => if x < (r:Int) - (d:Int) then 1 else
        if x < (r:Int) + 1 then 0 else
        if x < 3*(r:Int) - 2*(d:Int) - 2 then -1 else
        if x < 3*(r:Int) - (d:Int) - 1 then 0 else
        1)
      (by intro x lo hi; dsimp [P0]; intervals)
      (by intro i j lt e; dsimp [word,fiveBlockValue] at e; intervals) up
    dsimp [P0] at h0
    intervals
  · let P1 (x : Int) :=
        if x < (r:Int) - (d:Int) then -x else
        if x < 3*(r:Int) - (d:Int) - 1 then -(r:Int) + (d:Int) else
        -x + 2*(r:Int) - 1
    have h1 := potential_mono s hs word inj P1
      (fun x => if x < (r:Int) - (d:Int) then -1 else
        if x < 3*(r:Int) - (d:Int) - 1 then 0 else
        -1)
      (by intro x lo hi; dsimp [P1]; intervals)
      (by intro i j lt e; dsimp [word,fiveBlockValue] at e; intervals) down
    dsimp [P1] at h1
    intervals

/-- U,A,B,X,C,D,E with U and C descending. -/
private def sevenValue (r x : Int) :=
    if x < r then -x + 32*r else
    if x < 2*r - 4 then x - r else
    if x < 2*r - 1 then x + 22*r + 4 else
    if x < 2*r + 1 then x + 38*r + 1 else
    if x < 4*r - 8 then -x + 18*r + 1 else
    if x < 4*r - 5 then x + 4*r + 8 else
    x + 44*r + 5

set_option maxHeartbeats 0 in
private theorem sevenCore (r : Nat) (hr : 8 ≤ r) :
    IsAvoidingSeq r (fun i : Fin (5*r-7) => sevenValue r i.val) := by
  let word (i : Fin (5*r-7)) := sevenValue r i.val
  have size : ((5*r-7 : Nat) : Int) = 5*r - 7 := by omega
  have inj : Function.Injective word := by
    intro i j eq
    apply Fin.ext
    dsimp [word,sevenValue] at eq
    intervals
  refine ⟨inj,fun s hs hg => ?_⟩
  change IsGoodWindow (window word r s hs) at hg
  rcases hg with up | down
  · let P0 (x : Int) :=
        if x < (r:Int) then -x else
        if x < 2*(r:Int) - 4 then x - 2*(r:Int) else
        if x < 2*(r:Int) - 1 then -4 else
        if x < 2*(r:Int) + 1 then x - 2*(r:Int) - 3 else
        if x < 4*(r:Int) - 8 then -x + 2*(r:Int) - 1 else
        if x < 4*(r:Int) - 5 then -2*(r:Int) + 7 else
        x - 6*(r:Int) + 12
    have h0 := potential_mono s hs word inj P0
      (fun x => if x < (r:Int) then -1 else
        if x < 2*(r:Int) - 4 then 1 else
        if x < 2*(r:Int) - 1 then 0 else
        if x < 2*(r:Int) + 1 then 1 else
        if x < 4*(r:Int) - 8 then -1 else
        if x < 4*(r:Int) - 5 then 0 else
        1)
      (by intro x lo hi; dsimp [P0]; intervals)
      (by intro i j lt e; dsimp [word,sevenValue] at e; intervals) up
    let P4 (x : Int) :=
        if x < (r:Int) then 0 else
        if x < 2*(r:Int) - 4 then x - (r:Int) else
        if x < 2*(r:Int) + 1 then (r:Int) - 4 else
        if x < 4*(r:Int) - 8 then -x + 3*(r:Int) - 3 else
        if x < 4*(r:Int) - 5 then -(r:Int) + 5 else
        x - 5*(r:Int) + 10
    have h4 := potential_mono s hs word inj P4
      (fun x => if x < (r:Int) then 0 else
        if x < 2*(r:Int) - 4 then 1 else
        if x < 2*(r:Int) + 1 then 0 else
        if x < 4*(r:Int) - 8 then -1 else
        if x < 4*(r:Int) - 5 then 0 else
        1)
      (by intro x lo hi; dsimp [P4]; intervals)
      (by intro i j lt e; dsimp [word,sevenValue] at e; intervals) up
    dsimp [P0,P4] at h0 h4
    intervals
  · let P1 (x : Int) :=
        if x < (r:Int) then x else
        if x < 2*(r:Int) - 4 then -x + 2*(r:Int) else
        if x < 4*(r:Int) - 5 then 4 else
        -x + 4*(r:Int) - 1
    have h1 := potential_mono s hs word inj P1
      (fun x => if x < (r:Int) then 1 else
        if x < 2*(r:Int) - 4 then -1 else
        if x < 4*(r:Int) - 5 then 0 else
        -1)
      (by intro x lo hi; dsimp [P1]; intervals)
      (by intro i j lt e; dsimp [word,sevenValue] at e; intervals) down
    let P2 (x : Int) :=
        if x < (r:Int) then x else
        if x < 2*(r:Int) + 1 then -x + 2*(r:Int) else
        if x < 4*(r:Int) - 5 then x - 2*(r:Int) - 2 else
        2*(r:Int) - 7
    have h2 := potential_mono s hs word inj P2
      (fun x => if x < (r:Int) then 1 else
        if x < 2*(r:Int) + 1 then -1 else
        if x < 4*(r:Int) - 5 then 1 else
        0)
      (by intro x lo hi; dsimp [P2]; intervals)
      (by intro i j lt e; dsimp [word,sevenValue] at e; intervals) down
    let P3 (x : Int) :=
        if x < 2*(r:Int) - 1 then 0 else
        if x < 2*(r:Int) + 1 then -x + 2*(r:Int) - 1 else
        if x < 4*(r:Int) - 5 then x - 2*(r:Int) - 3 else
        2*(r:Int) - 8
    have h3 := potential_mono s hs word inj P3
      (fun x => if x < 2*(r:Int) - 1 then 0 else
        if x < 2*(r:Int) + 1 then -1 else
        if x < 4*(r:Int) - 5 then 1 else
        0)
      (by intro x lo hi; dsimp [P3]; intervals)
      (by intro i j lt e; dsimp [word,sevenValue] at e; intervals) down
    dsimp [P1,P2,P3] at h1 h2 h3
    intervals

/-- The two exterior runs and the central run descend. Each of the two
    five-entry interior runs is split to accommodate an exterior value level. -/
private def nineValue (r x : Int) :=
    if x < r then -x + 48*r else
    if x < 2*r - 4 then x - r else
    if x < 2*r - 1 then x + 38*r + 4 else
    if x < 2*r + 1 then x + 54*r + 1 else
    if x < 4*r - 10 then -x + 34*r + 1 else
    if x < 4*r - 8 then x + 4*r + 10 else
    if x < 4*r - 5 then x + 20*r + 8 else
    if x < 5*r - 9 then x + 60*r + 5 else
    -x + 21*r - 9

set_option maxHeartbeats 0 in
private theorem nineCore (r : Nat) (hr : 8 ≤ r) :
    IsAvoidingSeq r (fun i : Fin (6*r-9) => nineValue r i.val) := by
  let word (i : Fin (6*r-9)) := nineValue r i.val
  have size : ((6*r-9 : Nat) : Int) = 6*r - 9 := by omega
  have inj : Function.Injective word := by
    intro i j eq
    apply Fin.ext
    dsimp [word,nineValue] at eq
    intervals
  refine ⟨inj,fun s hs hg => ?_⟩
  change IsGoodWindow (window word r s hs) at hg
  rcases hg with up | down
  · let P0 (x : Int) :=
        if x < (r:Int) then -x else
        if x < 2*(r:Int) - 4 then x - 2*(r:Int) else
        if x < 2*(r:Int) - 1 then -4 else
        if x < 2*(r:Int) + 1 then x - 2*(r:Int) - 3 else
        if x < 4*(r:Int) - 10 then -x + 2*(r:Int) - 1 else
        if x < 4*(r:Int) - 8 then x - 6*(r:Int) + 19 else
        if x < 4*(r:Int) - 5 then -2*(r:Int) + 11 else
        if x < 5*(r:Int) - 9 then x - 6*(r:Int) + 16 else
        -x + 4*(r:Int) - 2
    have h0 := potential_mono s hs word inj P0
      (fun x => if x < (r:Int) then -1 else
        if x < 2*(r:Int) - 4 then 1 else
        if x < 2*(r:Int) - 1 then 0 else
        if x < 2*(r:Int) + 1 then 1 else
        if x < 4*(r:Int) - 10 then -1 else
        if x < 4*(r:Int) - 8 then 1 else
        if x < 4*(r:Int) - 5 then 0 else
        if x < 5*(r:Int) - 9 then 1 else
        -1)
      (by intro x lo hi; dsimp [P0]; intervals)
      (by intro i j lt e; dsimp [word,nineValue] at e; intervals) up
    let P6 (x : Int) :=
        if x < (r:Int) then 0 else
        if x < 2*(r:Int) - 4 then x - (r:Int) else
        if x < 2*(r:Int) + 1 then (r:Int) - 4 else
        if x < 4*(r:Int) - 10 then -x + 3*(r:Int) - 3 else
        if x < 4*(r:Int) - 5 then -(r:Int) + 7 else
        if x < 5*(r:Int) - 9 then x - 5*(r:Int) + 12 else
        3
    have h6 := potential_mono s hs word inj P6
      (fun x => if x < (r:Int) then 0 else
        if x < 2*(r:Int) - 4 then 1 else
        if x < 2*(r:Int) + 1 then 0 else
        if x < 4*(r:Int) - 10 then -1 else
        if x < 4*(r:Int) - 5 then 0 else
        if x < 5*(r:Int) - 9 then 1 else
        0)
      (by intro x lo hi; dsimp [P6]; intervals)
      (by intro i j lt e; dsimp [word,nineValue] at e; intervals) up
    dsimp [P0,P6] at h0 h6
    intervals
  · let P1 (x : Int) :=
        if x < (r:Int) then x else
        if x < 2*(r:Int) - 4 then -x + 2*(r:Int) else
        if x < 4*(r:Int) - 5 then 4 else
        if x < 5*(r:Int) - 9 then -x + 4*(r:Int) - 1 else
        x - 6*(r:Int) + 17
    have h1 := potential_mono s hs word inj P1
      (fun x => if x < (r:Int) then 1 else
        if x < 2*(r:Int) - 4 then -1 else
        if x < 4*(r:Int) - 5 then 0 else
        if x < 5*(r:Int) - 9 then -1 else
        1)
      (by intro x lo hi; dsimp [P1]; intervals)
      (by intro i j lt e; dsimp [word,nineValue] at e; intervals) down
    let P2 (x : Int) :=
        if x < (r:Int) then x else
        if x < 2*(r:Int) + 1 then -x + 2*(r:Int) else
        if x < 4*(r:Int) - 5 then x - 2*(r:Int) - 2 else
        if x < 5*(r:Int) - 9 then 2*(r:Int) - 7 else
        x - 3*(r:Int) + 2
    have h2 := potential_mono s hs word inj P2
      (fun x => if x < (r:Int) then 1 else
        if x < 2*(r:Int) + 1 then -1 else
        if x < 4*(r:Int) - 5 then 1 else
        if x < 5*(r:Int) - 9 then 0 else
        1)
      (by intro x lo hi; dsimp [P2]; intervals)
      (by intro i j lt e; dsimp [word,nineValue] at e; intervals) down
    let P3 (x : Int) :=
        if x < (r:Int) then x else
        if x < 2*(r:Int) - 4 then (r:Int) else
        if x < 4*(r:Int) - 10 then x - (r:Int) + 4 else
        if x < 5*(r:Int) - 9 then -x + 7*(r:Int) - 16 else
        x - 3*(r:Int) + 2
    have h3 := potential_mono s hs word inj P3
      (fun x => if x < (r:Int) then 1 else
        if x < 2*(r:Int) - 4 then 0 else
        if x < 4*(r:Int) - 10 then 1 else
        if x < 5*(r:Int) - 9 then -1 else
        1)
      (by intro x lo hi; dsimp [P3]; intervals)
      (by intro i j lt e; dsimp [word,nineValue] at e; intervals) down
    let P4 (x : Int) :=
        if x < 2*(r:Int) - 1 then 0 else
        if x < 2*(r:Int) + 1 then -x + 2*(r:Int) - 1 else
        if x < 4*(r:Int) - 5 then x - 2*(r:Int) - 3 else
        if x < 5*(r:Int) - 9 then 2*(r:Int) - 8 else
        x - 3*(r:Int) + 1
    have h4 := potential_mono s hs word inj P4
      (fun x => if x < 2*(r:Int) - 1 then 0 else
        if x < 2*(r:Int) + 1 then -1 else
        if x < 4*(r:Int) - 5 then 1 else
        if x < 5*(r:Int) - 9 then 0 else
        1)
      (by intro x lo hi; dsimp [P4]; intervals)
      (by intro i j lt e; dsimp [word,nineValue] at e; intervals) down
    let P5 (x : Int) :=
        if x < (r:Int) then x else
        if x < 2*(r:Int) - 4 then (r:Int) else
        if x < 4*(r:Int) - 10 then x - (r:Int) + 4 else
        if x < 4*(r:Int) - 8 then -x + 7*(r:Int) - 16 else
        3*(r:Int) - 8
    have h5 := potential_mono s hs word inj P5
      (fun x => if x < (r:Int) then 1 else
        if x < 2*(r:Int) - 4 then 0 else
        if x < 4*(r:Int) - 10 then 1 else
        if x < 4*(r:Int) - 8 then -1 else
        0)
      (by intro x lo hi; dsimp [P5]; intervals)
      (by intro i j lt e; dsimp [word,nineValue] at e; intervals) down
    dsimp [P1,P2,P3,P4,P5] at h1 h2 h3 h4 h5
    intervals

/-- The first r+1 positions increase and the next r-2 decrease. The first
    Q value exceeds precisely the initial a entries of P. -/
def HasPrefixSpec {M : Nat} (r a : Nat) (p : Fin M → Int) : Prop :=
  2*r-1 ≤ M ∧ a ≤ r+1 ∧
  (∀ i j, j.val ≤ r → i < j → p i < p j) ∧
  (∀ i j, r+1 ≤ i.val → j.val < 2*r-1 → i < j → p j < p i) ∧
  (∀ i j, i.val ≤ r → j.val = r+1 → (p i < p j ↔ i.val < a))

theorem five_block_core_avoids (r d : Nat) (hd : 4 ≤ d) (hr : 2*d+1 ≤ r) :
    let p (i : Fin (4*r-2*d-1)) := fiveBlockValue r d i.val
    IsAvoidingSeq r p ∧ HasPrefixSpec r (r-d) p ∧ HasPrefixSpec r (r-d) (fun i => -p i.rev) := by
  refine ⟨fiveCore r d hd hr,?_,?_⟩
  all_goals
    refine ⟨by omega,by omega,?_,?_,?_⟩
    all_goals intros; simp only [fiveBlockValue,Fin.rev] <;> intervals

private def sevenSeed (i : Fin 28) : Int :=
  #[20, 19, 18, 17, 16, 15, 14, 0, 1, 2, 11, 12, 13, 21, 22, 10, 9, 8, 7, 6,
    3, 4, 5, 23, 24, 25, 26, 27][i.val]!

private def sevenSeedBarriers (s : Nat) (up : Bool) : Nat × Nat :=
  if up then
    #[(0x03333333333321,2), (0x00444444444321,3), (0x40044444444321,3), (0x44004444444321,3), (0x44400444444321,3),
    (0x54321111100011,4), (0x54321555550005,4), (0x55543211111000,4), (0x44444321111100,3), (0x33333332111110,2),
    (0x03333333211111,2), (0x00444443214444,3), (0x00055555432111,4), (0x00006665432166,5), (0x00000777654321,6)][s]!
  else
    #[(0x21111111111111,1), (0x21222222222222,1), (0x03211111111111,2), (0x00876543210000,7), (0x00087654321000,7),
    (0x44444444432100,3), (0x33333333333210,2), (0x22222222222221,1), (0x22222222222221,1), (0x22222222222221,1),
    (0x21111111111111,1), (0x21222222222222,1), (0x22211111111111,1), (0x22212222222222,1), (0x22222111111111,1)][s]!

private theorem sevenSeedAgrees : IsAvoidingSeq 7
    (fun i : Fin (5*7-7) => sevenValue 7 i.val) := by
  have av : IsAvoidingSeq 7 sevenSeed := by
    apply certified_avoids _ sevenSeedBarriers <;> decide +kernel
  exact avoiding_orderIso (by decide +kernel) av

theorem seven_block_lower_bound (r : Nat) (hr : 7 ≤ r) :
    ∃ a : Fin (2*r*r - 3 - r%2) → Int, IsAvoidingSeq r a := by
  let p (i : Fin (5*r-7)) := sevenValue r i.val
  have av : IsAvoidingSeq r p := by
    by_cases h : r = 7
    · subst r; exact sevenSeedAgrees
    · exact sevenCore r (by omega)
  have left : InitialRun r p := by
    right; intro i j hj lt; dsimp [p,sevenValue]; intervals
  have right : TerminalRun r p := by
    left; intro i j hi lt; dsimp [p,sevenValue]; intervals
  obtain ⟨w,hw,_⟩ := attach_wings_avoids (by omega) (by omega) p av left right
  have room : r ≤ (r-2)*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ r-2 by omega)
  have prod := Nat.add_mul (r-2) 2 r
  rw [show r-2+2=r by omega] at prod
  have len : 5*r-7+2*wingLength r = 2*r*r - 3 - r%2 := by
    unfold wingLength
    simp only [Nat.mul_assoc]
    omega
  exact ⟨_,avoiding_cast len hw⟩

theorem nine_block_lower_bound (r : Nat) (hr : 8 ≤ r) :
    ∃ a : Fin (2*r*r + r - 5 - r%2) → Int, IsAvoidingSeq r a := by
  let p (i : Fin (6*r-9)) := nineValue r i.val
  have av : IsAvoidingSeq r p := by
    exact nineCore r hr
  have left : InitialRun r p := by
    right; intro i j hj lt; dsimp [p,nineValue]; intervals
  have right : TerminalRun r p := by
    right; intro i j hi lt; dsimp [p,nineValue]; intervals
  obtain ⟨w,hw,_⟩ := attach_wings_avoids (by omega) (by omega) p av left right
  have room : r ≤ (r-2)*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ r-2 by omega)
  have prod := Nat.add_mul (r-2) 2 r
  rw [show r-2+2=r by omega] at prod
  have len : 6*r-9+2*wingLength r = 2*r*r + r - 5 - r%2 := by
    unfold wingLength
    simp only [Nat.mul_assoc]
    omega
  exact ⟨_,avoiding_cast len hw⟩

theorem f7_lower_bound_94 : ∃ a : Fin 94 → Int, IsAvoidingSeq 7 a :=
  seven_block_lower_bound 7 (by decide)

theorem f8_lower_bound_131 : ∃ a : Fin 131 → Int, IsAvoidingSeq 8 a :=
  nine_block_lower_bound 8 (by decide)

private theorem interval_obstruction {r s M lo count dest cap : Nat} (w : Nat → Int)
    (hs : s+2*r ≤ M) (fit : s ≤ lo ∧ lo+count ≤ s+2*r) (small : cap < count)
    (lands : ∀ x y, lo ≤ x → x < lo+count → s ≤ y → y < s+2*r →
      ((x < y ∧ rel (w x) (w y)) ∨ (y < x ∧ rel (w y) (w x))) →
      dest ≤ y ∧ y < dest+cap) :
    ¬ PairInvolution rel (window (fun i : Fin M => w i.val) r s hs) := by
  intro h
  obtain ⟨m,inj,hm⟩ := partners h
  let idx (i : Fin count) : Fin (2*r) := ⟨lo+i.val-s,by omega⟩
  have mapped (i : Fin count) : dest ≤ s+(m (idx i)).val ∧ s+(m (idx i)).val < dest+cap := by
    have e := (hm (idx i)).2
    apply lands (s+(idx i).val) _ (by dsimp [idx]; omega) (by dsimp [idx]; omega) (by omega) (by omega)
    rcases e with ⟨lt,e⟩ | ⟨lt,e⟩
    · exact Or.inl ⟨by omega,e⟩
    · exact Or.inr ⟨by omega,e⟩
  let f (i : Fin count) : Fin cap := ⟨s+(m (idx i)).val-dest,by have := mapped i; omega⟩
  have le := image_count f (B := List.finRange cap) (List.nodup_finRange count)
    (by intro i _ j _ eq
        have := congrArg Fin.val eq
        have mi := mapped i
        have mj := mapped j
        dsimp [f] at this
        have e : m (idx i) = m (idx j) := Fin.ext (by omega)
        have e' := congrArg Fin.val (inj e)
        apply Fin.ext; dsimp [idx] at e'; omega) (by simp)
  simp at le
  omega

private theorem prepend_windows {r M a ell : Nat} (w : Nat → Int) (hr : 4 ≤ r)
    (_size : 2*r-1 ≤ M) (mode : (ell = 0 ∧ a+4 ≤ r) ∨ (2 ≤ ell ∧ a+2*ell+2 ≤ r))
    (inj : Function.Injective (fun i : Fin (M+r) => w i.val))
    (old : IsAvoidingSeq r (fun i : Fin M => w (r+i.val)))
    (U : ∀ i j, i < j → j < r → w j < w i)
    (P : ∀ i j, r ≤ i → i < j → j ≤ 2*r → w i < w j)
    (Q : ∀ i j, 2*r+1 ≤ i → i < j → j < 3*r-1 → w j < w i)
    (PQ : ∀ i j, r+a ≤ i → i ≤ 2*r → 2*r+1 ≤ j → j < 3*r-1 → w j < w i)
    (high : ∀ i j, i < r-ell → r ≤ j → j < 3*r-1 →
      (ell = 0 → j < 2*r-1 ∨ 2*r < j) → w j < w i)
    (low : ∀ i j, r-ell ≤ i → i < r → r < j → j ≤ 2*r → w i < w j)
    (final : ell = 0 → ∀ i, i < r → w i < w (2*r-1)) :
    IsAvoidingSeq r (fun i : Fin (M+r) => w i.val) := by
  refine ⟨inj,fun s hs hg => ?_⟩
  by_cases inside : r ≤ s
  · apply old.2 (s-r) (by omega)
    have e : window (fun i : Fin M => w (r+i.val)) r (s-r) (by omega) =
        window (fun i : Fin (M+r) => w i.val) r s hs := by
      funext i; change w (r+(s-r+i.val)) = w (s+i.val); congr 1; omega
    rwa [e]
  rcases (good_iff_pairInvolution _).mp hg with h | h
  · by_cases bulky : (ell = 0 ∧ s+2 < r) ∨ (0 < ell ∧ s < r-ell)
    · rcases bulky with ⟨zero,hs'⟩ | ⟨pos,hs'⟩
      · apply interval_obstruction w hs (lo := s) (count := r-s) (dest := 2*r-1) (cap := 2)
          (by omega) (by omega) _ h
        intro x y hx he hy hend edge
        rcases edge with ⟨lt,e⟩ | ⟨lt,e⟩
        · by_cases yu : y < r
          · have := U x y lt yu; omega
          · by_cases ok : y < 2*r-1 ∨ 2*r < y
            · have := high x y (by omega) (by omega) (by omega) (by omega); omega
            · omega
        · have := U y x lt (by omega); omega
      · apply no_pairInvolution_of_isolated (i := (⟨0,by omega⟩ : Fin (2*r))) _ h
        intro j edge
        rcases edge with ⟨lt,e⟩ | ⟨lt,e⟩
        · change w s < w (s+j.val) at e
          by_cases yu : s+j.val < r
          · have := U s (s+j.val) (by change 0 < j.val at lt; omega) yu; omega
          · have := high s (s+j.val) hs' (by omega) (by omega) (by omega); omega
        · change j.val < 0 at lt; omega
    · let dest := if ell = 0 then r else s
      apply interval_obstruction w hs (lo := 2*r+1) (count := s-1)
        (dest := dest) (cap := r+a-dest) (by omega) (by dsimp [dest]; split <;> omega) _ h
      intro x y hx he hy hend edge
      have ltEnd : y < r+a := by
        rcases edge with ⟨lt,e⟩ | ⟨lt,e⟩
        · have := Q x y hx lt (by omega); omega
        · by_cases yy : y ≤ 2*r
          · by_cases ok : r+a ≤ y
            · have := PQ y x ok yy hx (by omega); omega
            · omega
          · have := Q y x (by omega) lt (by omega); omega
      dsimp [dest]
      split
      · rename_i zero
        by_cases yy : y < r
        · have := high y x (by omega) (by omega) (by omega) (by omega)
          rcases edge with ⟨lt,e⟩ | ⟨lt,e⟩ <;> omega
        · omega
      · omega
  · by_cases start : s = 0
    · subst s
      by_cases zero : ell = 0
      · apply no_pairInvolution_of_isolated (i := (⟨2*r-1,by omega⟩ : Fin (2*r))) _ h
        intro j edge
        rcases edge with ⟨lt,e⟩ | ⟨lt,e⟩
        · change 2*r-1 < j.val at lt; omega
        · change w (0+j.val) > w (0+(2*r-1)) at e
          simp only [Nat.zero_add] at e
          by_cases early : j.val < r
          · have := final zero _ early; omega
          · have := P j.val (2*r-1) (by omega) lt (by omega); omega
      · apply interval_obstruction w hs (lo := r+1) (count := r-1) (dest := 0)
          (cap := r-ell) (by omega) (by omega) _ h
        intro x y hx he hy hend edge
        rcases edge with ⟨lt,e⟩ | ⟨lt,e⟩
        · have := P x y (by omega) lt (by omega); omega
        · by_cases yy : r ≤ y
          · have := P y x yy lt (by omega); omega
          · by_cases high' : y < r-ell
            · omega
            · have := low y x (by omega) (by omega) (by omega) (by omega); omega
    · apply no_desc_run (start := r-s) (by omega) _ h
      intro i j hi hj lt
      exact P (s+i.val) (s+j.val) (by omega) (by omega) (by omega)
/-- Placement of the new r positions relative to the scaled old values.
    For ell=0 the whole block occupies the final insertion gap. -/
def PrependLayout {r M : Nat} (ell : Nat) (w : Fin (M+r) → Int) : Prop :=
  (∀ i j, i.val < r-ell → r ≤ j.val → 0 < ell → w j < w i) ∧
  (∀ i j, r-ell ≤ i.val → i.val < r → j.val = r → w j < w i) ∧
  (∀ i j, r-ell ≤ i.val → i.val < r → j.val = r+1 → w i < w j) ∧
  (ell = 0 → ∀ i j, i.val < r → j.val = r+(r-2) → w j < w i) ∧
  (ell = 0 → ∀ i j, i.val < r → j.val = r+(r-1) → w i < w j)

private theorem prepend_construct {r M a ell : Nat} (p : Fin M → Int)
    (hr : 4 ≤ r) (av : IsAvoidingSeq r p) (spec : HasPrefixSpec r a p)
    (mode : (ell = 0 ∧ a+4 ≤ r) ∨ (2 ≤ ell ∧ a+2*ell+2 ≤ r)) :
    ∃ w : Fin (M+r) → Int, IsAvoidingSeq r w ∧ HasPrefixSpec r (r-ell) (fun i => -w i) ∧
      (∀ i : Fin M, w ⟨r+i.val,by omega⟩ = ((r:Int)+1)*p i) ∧ PrependLayout (r := r) ell w := by
  obtain ⟨size,_,inc,dec,rank⟩ := spec
  obtain ⟨B,_,bound⟩ := bound_values p
  let q (i : Nat) := if h : i < M then p ⟨i,h⟩ else 0
  have qi (x y : Nat) (lt : x < y) (hi : y ≤ r) : q x < q y := by
    have h := inc ⟨x,by omega⟩ ⟨y,by omega⟩ hi lt
    simpa [q,show x<M by omega, show y<M by omega] using h
  have qd (x y : Nat) (lo : r+1 ≤ x) (lt : x < y) (hi : y < 2*r-1) : q y < q x := by
    have h := dec ⟨x,by omega⟩ ⟨y,by omega⟩ lo hi lt
    simpa [q,show x<M by omega, show y<M by omega] using h
  have qr (x y : Nat) (lo : a ≤ x) (hi : x ≤ r) (yl : r+1 ≤ y) (yh : y < 2*r-1) : q y < q x := by
    let i : Fin M := ⟨x,by omega⟩
    let j : Fin M := ⟨r+1,by omega⟩
    have h := (rank i j hi rfl)
    have ne : p i ≠ p j := fun eq => (show i ≠ j by intro e; have := congrArg Fin.val e; dsimp [i,j] at this; omega) (av.1 eq)
    have base : q (r+1) < q x := by
      have hh : ¬ p i < p j := fun e => (Nat.not_lt.mpr lo) (h.mp e)
      simp only [q,show r+1<M by omega,show x<M by omega,dite_true]
      change p j < p i
      omega
    by_cases eq : y = r+1
    · simpa [eq] using base
    · have := qd (r+1) y (by omega) (by omega) yh; omega
  let K := (r:Int)+1
  let key := if ell=0 then q (r-2) else B+1
  let slot (i : Nat) := if i < r-ell then key else q 0
  let w (i : Nat) := if i < r then K*slot i + (r-i : Nat) else K*q (i-r)
  have scaled (x y : Int) (h : x < y) : K*x + r < K*y := by
    have e := Int.mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) (show 0 ≤ K by dsimp [K]; omega)
    rw [Int.mul_add,Int.mul_one] at e
    dsimp [K] at *; omega
  have mulOrd (x y : Int) : K*x < K*y ↔ x < y :=
    by
      have := fun h => scaled x y h
      have := fun h => scaled y x h
      by_cases e : x=y <;> first | simp [e] | omega
  have gap (x y : Nat) (hx : x < r) (hy : r ≤ y) :
      (w y < w x ↔ q (y-r) ≤ slot x) ∧ (w x < w y ↔ slot x < q (y-r)) := by
    have h₁ := fun h => scaled (slot x) (q (y-r)) h
    have h₂ := fun h => scaled (q (y-r)) (slot x) h
    simp only [w,hx,ite_true,Nat.not_lt.mpr hy,ite_false]
    by_cases h : slot x = q (y-r)
    · rw [h]; omega
    · rcases Int.lt_or_gt_of_ne h with hh | hh
      · have := h₁ hh; omega
      · have := h₂ hh; omega
  have oldVal (i : Fin M) : w (r+i.val) = K*p i := by simp [w,q,i.isLt,show ¬ r+i.val<r by omega]
  have oldAv : IsAvoidingSeq r (fun i : Fin M => w (r+i.val)) :=
    avoiding_orderIso (by intro i j; rw [oldVal,oldVal,mulOrd]) av
  have qB (i : Nat) (hi : i < M) : q i ≤ B := by simpa [q,hi] using (bound ⟨i,hi⟩).2
  have above : q 0 < key := by
    unfold key; split
    · apply qi <;> omega
    · have := qB 0 (by omega); omega
  have U (i j : Nat) (lt : i < j) (hi : j < r) : w j < w i := by
    have := scaled (q 0) key above
    simp only [w,slot,hi,show i<r by omega,ite_true]
    intervals
  have inj : Function.Injective (fun i : Fin (M+r) => w i.val) := by
    intro i j eq
    change w i.val = w j.val at eq
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · have f := fun h => U i.val j.val h hj
      have g := fun h => U j.val i.val h hi
      apply Fin.ext; omega
    · have h := gap i.val j.val hi (by omega); omega
    · have h := gap j.val i.val hj (by omega); omega
    · have h := congrArg Fin.val (oldAv.1 (a₁ := ⟨i.val-r,by omega⟩) (a₂ := ⟨j.val-r,by omega⟩) (by
        change w (r+(i.val-r)) = w (r+(j.val-r))
        simpa [Nat.add_sub_of_le (Nat.le_of_not_gt hi),Nat.add_sub_of_le (Nat.le_of_not_gt hj)] using eq))
      apply Fin.ext; dsimp at h; omega
  have suffix (i j : Nat) (hi : r ≤ i) (hj : r ≤ j) :
      w i < w j ↔ q (i-r) < q (j-r) := by simp [w,Nat.not_lt.mpr hi,Nat.not_lt.mpr hj,mulOrd]
  have hAv := prepend_windows w hr size mode inj oldAv U
    (fun i j lo lt hi => (suffix _ _ lo (by omega)).mpr (qi _ _ (by omega) (by omega)))
    (fun i j lo lt hi => (suffix _ _ (by omega) (by omega)).mpr (qd _ _ (by omega) (by omega) (by omega)))
    (fun i j lo hi yl yh => (suffix _ _ (by omega) (by omega)).mpr (qr _ _ (by omega) (by omega) (by omega) (by omega)))
    (by intro i j hi lo top cond
        apply (gap i j (by omega) lo).1.mpr
        simp only [slot,hi,ite_true,key]
        split
        · rename_i zero
          rcases cond zero with h | h
          · by_cases eq : j-r = r-2
            · simp [eq]
            · have := qi (j-r) (r-2) (by omega) (by omega); omega
          · have := qr (r-2) (j-r) (by omega) (by omega) (by omega) (by omega); omega
        · have := qB (j-r) (by omega); omega)
    (by intro i j hi he lo top
        apply (gap i j he (by omega)).2.mpr
        simp only [slot,Nat.not_lt.mpr hi,ite_false]
        apply qi <;> omega)
    (by intro zero i hi
        apply (gap i (2*r-1) hi (by omega)).2.mpr
        simp [slot,key,zero,hi]
        apply qi <;> omega)
  have layout : PrependLayout (r := r) ell (fun i : Fin (M+r) => w i.val) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i j hi hj pos
      apply (gap i.val j.val (by omega) hj).1.mpr
      have := qB (j.val-r) (by omega)
      simp [slot,hi,key,show ell≠0 by omega]; omega
    · intro i j lo hi hj
      apply (gap i.val j.val hi (by omega)).1.mpr
      simp [slot,Nat.not_lt.mpr lo,hj]
    · intro i j lo hi hj
      apply (gap i.val j.val hi (by omega)).2.mpr
      simp [slot,Nat.not_lt.mpr lo,hj]
      apply qi <;> omega
    · intro zero i j hi hj
      apply (gap i.val j.val hi (by omega)).1.mpr
      simp [slot,key,zero,hi,hj]
    · intro zero i j hi hj
      apply (gap i.val j.val hi (by omega)).2.mpr
      simp [slot,key,zero,hi,hj]
      apply qi <;> omega
  refine ⟨_,hAv,⟨by omega,by omega,?_,?_,?_⟩,oldVal,layout⟩
  · intro i j hi lt
    apply Int.neg_lt_neg
    by_cases hj : j.val < r
    · exact U _ _ lt hj
    · apply (gap _ _ (by omega) (by omega)).1.mpr
      have e : j.val-r = 0 := by omega
      simp only [slot,e]; split <;> omega
  · intro i j lo hi lt
    apply Int.neg_lt_neg
    apply (suffix _ _ (by omega) (by omega)).mpr
    apply qi <;> omega
  · intro i j hi hj
    change -w i.val < -w j.val ↔ _
    simp only [Int.neg_lt_neg_iff]
    by_cases ip : i.val < r
    · rw [(gap _ _ ip (by omega)).1]
      have e : j.val-r=1 := by omega
      rw [e]; unfold slot
      have small := qi 0 1 (by omega) (by omega)
      have big : q 1 ≤ key := by
        unfold key; split
        · have := qi 1 (r-2) (by omega) (by omega); omega
        · have := qB 1 (by omega); omega
      split <;> omega
    · rw [suffix _ _ (by omega) (by omega)]
      have e : j.val-r=1 := by omega
      have e' : i.val-r=0 := by omega
      have := qi 0 1 (by omega) (by omega)
      rw [e,e']; omega
theorem upper_prepend_step {r M a ell : Nat} (p : Fin M → Int)
    (av : IsAvoidingSeq r p) (spec : HasPrefixSpec r a p)
    (he : 2 ≤ ell) (room : a+2*ell+2 ≤ r) :
    ∃ w : Fin (M+r) → Int, IsAvoidingSeq r w ∧ HasPrefixSpec r (r-ell) (fun i => -w i) ∧
      (∀ i : Fin M, w ⟨r+i.val,by omega⟩ = ((r:Int)+1)*p i) ∧ PrependLayout (r := r) ell w :=
  prepend_construct p (by omega) av spec (.inr ⟨he,room⟩)

theorem final_prepend_step {r M a : Nat} (p : Fin M → Int)
    (av : IsAvoidingSeq r p) (spec : HasPrefixSpec r a p) (room : a+4 ≤ r) :
    ∃ w : Fin (M+r) → Int, IsAvoidingSeq r w ∧
      (∀ i j, j.val ≤ r → i < j → w j < w i) ∧
      (∀ i : Fin M, w ⟨r+i.val,by omega⟩ = ((r:Int)+1)*p i) ∧ PrependLayout (r := r) 0 w := by
  obtain ⟨w,hw,hp,eq⟩ := prepend_construct (ell := 0) p (by omega) av spec (.inl ⟨rfl,room⟩)
  exact ⟨w,hw,fun i j hi lt => Int.neg_lt_neg_iff.mp (hp.2.2.1 i j hi lt),eq⟩

def iterationSlack (k : Nat) := 3*2^k-2

private def EndResult {r M : Nat} (p : Fin M → Int) (t : Nat) :=
  ∃ w : Fin (M+t) → Int, IsAvoidingSeq r w ∧ InitialRun r w ∧
    ∃ K : Int, 0 < K ∧ ∀ i : Fin M, w ⟨t+i.val,by omega⟩ = K*p i

private theorem iterate_end {r : Nat} (k : Nat) (hk : 1 ≤ k) {M a : Nat} (p : Fin M → Int)
    (av : IsAvoidingSeq r p) (spec : HasPrefixSpec r a p) (room : a+iterationSlack k ≤ r) :
    ∃ w : Fin (M+k*r) → Int, IsAvoidingSeq r w ∧ InitialRun r w ∧
      ∃ K : Int, 0 < K ∧ ∀ i : Fin M, w ⟨k*r+i.val,by omega⟩ = K*p i := by
  induction k generalizing M a with
  | zero => omega
  | succ k ih =>
    by_cases zero : k = 0
    · subst k
      simp [iterationSlack] at room
      obtain ⟨w,hw,run,eq,_⟩ := final_prepend_step p av spec room
      change EndResult (r := r) p (1*r)
      rw [Nat.one_mul]
      exact (show ∃ w : Fin (M+r) → Int, IsAvoidingSeq r w ∧ InitialRun r w ∧
        ∃ K : Int, 0<K ∧ ∀ i : Fin M, w ⟨r+i.val,by omega⟩ = K*p i from
          ⟨w,hw,.inr run,(r:Int)+1,by omega,eq⟩)
    · have pow : 0 < 2^k := Nat.pow_pos (by decide)
      have slack : iterationSlack (k+1) = 2*iterationSlack k+2 := by
        simp only [iterationSlack,Nat.pow_succ,Nat.mul_comm (2^k) 2]; omega
      have pow2 : 2 ≤ 2^k := by
        cases k with
        | zero => omega
        | succ j => have := Nat.pow_pos (a := 2) (n := j) (by decide); rw [Nat.pow_succ]; omega
      obtain ⟨u,hu,us,ue,_⟩ := upper_prepend_step p av spec (ell := iterationSlack k)
        (by unfold iterationSlack; omega) (by omega)
      obtain ⟨v,hv,vr,K,Kpos,ve⟩ := ih (by omega) (fun i => -u i) (avoiding_neg hu) us (by omega)
      have len : M+r+k*r = M+(k+1)*r := by rw [Nat.succ_mul]; omega
      let w (i : Fin (M+(k+1)*r)) := -v (i.cast len.symm)
      refine ⟨w,avoiding_cast len (avoiding_neg hv),?_,K*((r:Int)+1),
        Int.mul_pos Kpos (by omega),?_⟩
      · rcases vr with inc | dec
        · right; intro i j hi lt; exact Int.neg_lt_neg (inc _ _ hi lt)
        · left; intro i j hi lt; exact Int.neg_lt_neg (dec _ _ hi lt)
      · intro i
        let j : Fin (M+r) := ⟨r+i.val,by omega⟩
        have e := ve j
        have same : ((⟨(k+1)*r+i.val,by omega⟩ : Fin (M+(k+1)*r)).cast len.symm) =
            ⟨k*r+j.val,by omega⟩ := by apply Fin.ext; dsimp [j]; rw [Nat.succ_mul]; omega
        dsimp only [w]; rw [same,e]
        change -(K * -u ⟨r+i.val,_⟩) = _
        rw [ue i,Int.mul_neg,Int.neg_neg,Int.mul_assoc]

private theorem reverse_spec {M t r a : Nat} {p : Fin M → Int} {u : Fin (M+t) → Int}
    (hr : 4 ≤ r) (spec : HasPrefixSpec r a (fun i => -p i.rev)) {K : Int} (pos : 0<K)
    (eq : ∀ i : Fin M, u ⟨t+i.val,by omega⟩ = K*p i) :
    HasPrefixSpec r a (fun i => -u i.rev) := by
  obtain ⟨sz,ar,inc,dec,rank⟩ := spec
  have cmp (i j : Fin (M+t)) (hi : i.val<M) (hj : j.val<M) :
      -u i.rev < -u j.rev ↔ -p (⟨i.val,hi⟩ : Fin M).rev < -p (⟨j.val,hj⟩ : Fin M).rev := by
    have atIndex (x : Fin (M+t)) (hx : x.val<M) :
        u x.rev = K*p (⟨x.val,hx⟩ : Fin M).rev := by
      rw [← eq (⟨x.val,hx⟩ : Fin M).rev]; congr 1
      apply Fin.ext; simp [Fin.rev]; omega
    rw [atIndex i hi,atIndex j hj]
    simp only [Int.neg_lt_neg_iff]
    constructor
    · intro h
      apply Classical.byContradiction; intro no
      have := Int.mul_le_mul_of_nonneg_left (Int.not_lt.mp no) (Int.le_of_lt pos)
      omega
    · exact fun h => Int.mul_lt_mul_of_pos_left h pos
  refine ⟨by omega,ar,?_,?_,?_⟩
  · intro i j hj lt
    apply (cmp i j (by omega) (by omega)).mpr
    exact inc _ _ hj lt
  · intro i j hi hj lt
    apply (cmp j i (by omega) (by omega)).mpr
    exact dec _ _ hi hj lt
  · intro i j hi hj
    rw [cmp i j (by omega) (by omega)]
    exact rank _ _ hi hj

theorem improved_iterated_lower_bound (r k : Nat) (hk : 1 ≤ k) (hr : 6*2^k-3 ≤ r) :
    ∃ a : Fin (2*r*r+(2*k-1)*r+7-6*2^k-r%2) → Int, IsAvoidingSeq r a := by
  let d := iterationSlack k
  have pow : 2 ≤ 2^k := by
    cases k with
    | zero => omega
    | succ j => have := Nat.pow_pos (a := 2) (n := j) (by decide); rw [Nat.pow_succ]; omega
  have hd : 4 ≤ d := by dsimp [d,iterationSlack]; omega
  have room : 2*d+1 ≤ r := by dsimp [d,iterationSlack]; omega
  let M := 4*r-2*d-1
  let p (i : Fin M) := fiveBlockValue r d i.val
  obtain ⟨hp,ps,pt⟩ := five_block_core_avoids r d hd room
  obtain ⟨u,hu,left,K,pos,ue⟩ := iterate_end k hk p hp ps (by change r-d+d ≤ r; omega)
  have sp := reverse_spec (by omega) pt pos ue
  obtain ⟨v,hv,first,J,jpos,ve⟩ := iterate_end k hk _ (avoiding_rev_neg hu) sp (by change r-d+d ≤ r; omega)
  have tail (i : Fin (M+k*r+k*r)) (hi : M+k*r+k*r ≤ i.val+r+1) :
      ∃ j : Fin (M+k*r), j.val = M+k*r+k*r-1-i.val ∧ v i = J*(-u j) := by
    let q : Fin (M+k*r) := ⟨i.val-k*r,by have := i.isLt; omega⟩
    have e : (⟨k*r+q.val,by omega⟩ : Fin (M+k*r+k*r)) = i := by
      apply Fin.ext; dsimp [q,M] at *; omega
    refine ⟨q.rev,by dsimp [q,Fin.rev,M] at *; omega,?_⟩
    simpa only [e] using ve q
  have last : TerminalRun r v := by
    rcases left with inc | dec
    · left; intro i j hi lt
      obtain ⟨x,hx,ex⟩ := tail i hi
      obtain ⟨y,hy,ey⟩ := tail j (by omega)
      rw [ex,ey]
      apply Int.mul_lt_mul_of_pos_left _ jpos
      exact Int.neg_lt_neg (inc y x (by omega) (by change y.val<x.val; omega))
    · right; intro i j hi lt
      obtain ⟨x,hx,ex⟩ := tail i hi
      obtain ⟨y,hy,ey⟩ := tail j (by omega)
      rw [ex,ey]
      apply Int.mul_lt_mul_of_pos_left _ jpos
      exact Int.neg_lt_neg (dec y x (by omega) (by change y.val<x.val; omega))
  obtain ⟨w,hw,_⟩ := attach_wings_avoids (by omega) (by omega) v hv first last
  have prod := Nat.add_mul (r-2) 2 r
  rw [show r-2+2=r by omega] at prod
  have pos' : r ≤ (r-2)*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ r-2 by omega)
  have km := Nat.add_mul (2*k-1) 1 r
  rw [show 2*k-1+1=2*k by omega,Nat.one_mul,Nat.mul_assoc] at km
  have len : M+k*r+k*r+2*wingLength r = 2*r*r+(2*k-1)*r+7-6*2^k-r%2 := by
    simp only [M,wingLength,Nat.mul_assoc,d,iterationSlack]
    omega
  exact ⟨_,avoiding_cast len hw⟩

private theorem matching_on_window {r N s : Nat} (hs : s+2*r ≤ N) (w : Fin N → Int)
    (av : IsAvoidingSeq r w) (up : Bool) (m : Nat → Nat)
    (fits : ∀ i, i<2*r → m i<2*r) (inv : ∀ i, i<2*r → m (m i)=i)
    (free : ∀ i, i<2*r → m i ≠ i)
    (ed : ∀ i (hi : i<2*r), i<m i →
      let x := w ⟨s+i,by omega⟩
      let y := w ⟨s+m i,by have := fits i hi; omega⟩
      if up then x<y else y<x) : False := by
  apply av.2 s hs
  apply (good_iff_pairInvolution _).mpr
  have h : PairInvolution (fun x y => if up then x<y else y<x) (window w r s hs) :=
    ⟨fun i => ⟨m i.val,fits i.val i.isLt⟩,fun i =>
      ⟨Fin.ext (inv i.val i.isLt),fun eq => free i.val i.isLt (congrArg Fin.val eq),ed i.val i.isLt⟩⟩
  cases up
  · exact .inr h
  · exact .inl h

/-- Match the first and last z positions in parallel. Reflect the middle
    interval, whose even length makes reflection fixed-point-free. -/
private theorem outer_matching {r N s z : Nat} (hs : s+2*r ≤ N) (hz : z ≤ r)
    (w : Fin N → Int) (av : IsAvoidingSeq r w)
    (cross : ∀ i (hi : i<z), w ⟨s+i,by omega⟩ < w ⟨s+(2*r-z+i),by omega⟩)
    (mid : ∀ i j, z ≤ i → (lt : i<j) → (hj : j<2*r-z) →
      w ⟨s+i,by omega⟩ < w ⟨s+j,by omega⟩) : False := by
  let m i := if i<z then 2*r-z+i else if i<2*r-z then 2*r-1-i else i-(2*r-z)
  refine matching_on_window hs w av true m ?_ ?_ ?_ ?_
  · intro i hi; dsimp [m]; intervals
  · intro i hi; dsimp [m]; intervals
  · intro i hi; dsimp [m]; intervals
  · intro i hi lt
    change w ⟨s+i,_⟩ < w ⟨s+m i,_⟩
    dsimp [m] at lt ⊢; split
    · rename_i h; exact cross i h
    · split
      · rename_i h; apply mid <;> intervals
      · intervals

private theorem worst_window {r N s b a : Nat} (hs : s+2*r ≤ N) (hb : b ≤ r-1)
    (hr : 4 ≤ r) (ha : 2 ≤ a) (enough : r-1-b ≤ b+a) (w : Fin N → Int) (av : IsAvoidingSeq r w)
    (P : ∀ i j : Fin N, s+b ≤ i.val → i<j → j.val ≤ s+b+r → w i<w j)
    (XP : ∀ i j : Fin N, s ≤ i.val → i.val < s+b → s+b < j.val → j.val ≤ s+b+r → w i<w j)
    (PQ : ∀ i j : Fin N, s+b ≤ i.val → i.val < s+b+a → i.val ≤ s+b+r →
      s+b+r < j.val → j.val < s+2*r → w i<w j) : False := by
  let z := max b (r-1-b)
  apply outer_matching (z := z) hs (by dsimp [z]; omega) w av
  · intro i hi
    dsimp [z] at *
    by_cases q : 2*r-max b (r-1-b)+i ≤ b+r
    · apply XP <;> dsimp <;> omega
    · by_cases x : i < b
      · let j : Fin N := ⟨s+b+1,by omega⟩
        exact Int.lt_trans (XP _ j (by dsimp; omega) (by dsimp; omega)
          (by dsimp [j]; omega) (by dsimp [j]; omega))
          (PQ j _ (by dsimp [j]; omega) (by dsimp [j]; omega) (by dsimp [j]; omega)
            (by dsimp; omega) (by dsimp; omega))
      · apply PQ <;> dsimp <;> omega
  · intro i j hi lt hj; apply P <;> try change s+i < s+j
    all_goals dsimp [z] at * <;> omega

/-- The integer rank parameter in the new prefix plus its slack equals r. -/
def RestoresPrefix {N : Nat} (r d : Nat) (w : Fin N → Int) :=
  ∃ a, a+d = r ∧ HasPrefixSpec r a (fun i => -w i)

def SuffixOrderIso {N : Nat} (m : Nat) (p : Fin N → Int) (w : Fin (m+N) → Int) :=
  ∀ i j : Fin N, p i < p j ↔ w ⟨m+i.val,by omega⟩ < w ⟨m+j.val,by omega⟩
private theorem two_even_runs {r N s cut pad : Nat} (hs : s+2*r ≤ N)
    (bounds : pad ≤ 1 ∧ pad ≤ cut ∧ cut ≤ 2*r-pad) (even : (cut-pad)%2=0)
    (w : Fin N → Int) (av : IsAvoidingSeq r w)
    (outside : ∀ i (hi : i<pad), w ⟨s+i,by omega⟩ < w ⟨s+(2*r-1-i),by omega⟩)
    (first : ∀ i j (_lo : pad ≤ i) (lt : i<j) (hi : j<cut),
      w ⟨s+i,by omega⟩ < w ⟨s+j,by omega⟩)
    (last : ∀ i j (_lo : cut ≤ i) (lt : i<j) (hi : j<2*r-pad),
      w ⟨s+i,by omega⟩ < w ⟨s+j,by omega⟩) : False := by
  let m i := if i<pad then 2*r-1-i else if i<cut then pad+cut-1-i
    else if i<2*r-pad then cut+(2*r-pad)-1-i else 2*r-1-i
  refine matching_on_window hs w av true m ?_ ?_ ?_ ?_
  · intro i hi; dsimp [m]; intervals
  · intro i hi; dsimp [m]; intervals
  · intro i hi; dsimp [m]; intervals
  · intro i hi lt; change w ⟨s+i,_⟩ < w ⟨s+m i,_⟩
    dsimp [m] at lt ⊢; split
    · exact outside i (by omega)
    · split
      · apply first <;> intervals
      · split
        · apply last <;> intervals
        · intervals

private theorem sharp_at_full {r m a' : Nat} (hr : 4 ≤ r) (full : m=2*r-1) (apos : a'<r)
    (w : Fin (m+(2*r-1)) → Int) (av : IsAvoidingSeq r w)
    (P : ∀ i j, m ≤ i.val → i<j → j.val ≤ m+r → w i<w j)
    (S : ∀ i j, j.val ≤ r → i<j → w j<w i)
    (T : ∀ i j, r+1 ≤ i.val → j.val < 2*r-1 → i<j → w i<w j)
    (low : ∀ i j, a' ≤ i.val → i.val ≤ r → j.val=r+1 → w i<w j) : False := by
  let F := Fin (m+(2*r-1))
  let u : F := ⟨r,by omega⟩
  let v : F := ⟨m+r,by omega⟩
  have head (i j : F) (lo : r ≤ i.val) (hi : j.val<m) (lt : i<j) : w i<w j := by
    change i.val < j.val at lt
    by_cases h : i.val = r
    · let t : F := ⟨r+1,by omega⟩
      have a := low i t (by omega) (by omega) rfl
      by_cases eq : j=t
      · simpa [eq] using a
      · have ne : j.val ≠ r+1 := fun e => eq (Fin.ext e)
        exact Int.lt_trans a (T t j (by dsimp [t]; omega) (by omega) (by change r+1<j.val; omega))
    · exact T i j (by omega) (by omega) lt
  by_cases parity : r%2=1
  · apply two_even_runs (s := r) (cut := r-1) (pad := 0) (by omega) (by omega) (by omega) w av
    · intro i hi; omega
    · intro i j lo lt hi; apply head <;> first | change r+i < r+j; omega | dsimp; omega
    · intro i j lo lt hi; apply P <;> first | change r+i < r+j; omega | dsimp; omega
  by_cases asc : w u < w v
  · apply two_even_runs (s := r) (cut := r-1) (pad := 1) (by omega) (by omega) (by omega) w av
    · intro i hi
      have eq : i=0 := by omega
      subst i
      have e : r+(2*r-1-0) = m+r := by omega
      simpa only [Nat.add_zero,e] using asc
    · intro i j lo lt hi; apply head <;> first | change r+i < r+j; omega | dsimp; omega
    · intro i j lo lt hi; apply P <;> first | change r+i < r+j; omega | dsimp; omega
  · have ne : w u ≠ w v := fun e => (show u ≠ v by
        intro h; have := congrArg Fin.val h; dsimp [u,v] at this; omega) (av.1 e)
    have dominates (i j : F) (lo : m-r ≤ i.val) (hi : i.val<m)
        (pl : m ≤ j.val) (ph : j.val<m+r) : w j<w i := by
      have small := P j v pl (by change j.val<m+r; omega) (by dsimp [v]; omega)
      by_cases h : i.val < r
      · have := S i u (by dsimp [u]; omega) h; omega
      · by_cases eq : i=u
        · subst i; omega
        · have := head u i (by dsimp [u]; omega) hi
            (by change r<i.val; have : i.val≠r := fun h => eq (Fin.ext h); omega)
          omega
    let mate i := if i<r then i+r else i-r
    refine matching_on_window (s := m-r) (by omega) w av false mate ?_ ?_ ?_ ?_
    · intro i hi; dsimp [mate]; intervals
    · intro i hi; dsimp [mate]; intervals
    · intro i hi; dsimp [mate]; intervals
    · intro i hi lt
      change w ⟨m-r+mate i,_⟩ < w ⟨m-r+i,_⟩
      dsimp [mate] at lt ⊢; split
      · apply dominates <;> dsimp <;> omega
      · intervals
theorem scalar_extension_worst_case (r a : Nat) (hr : 4 ≤ r) (ha : 2 ≤ a) (top : a ≤ r+1) :
    ∃ p : Fin (2*r-1) → Int, IsAvoidingSeq r p ∧ HasPrefixSpec r a p ∧
      ∀ (m d : Nat), 1 ≤ m → m ≤ 2*r-1 → 1 ≤ d →
      ∀ w : Fin (m+(2*r-1)) → Int, SuffixOrderIso m p w →
        IsAvoidingSeq r w → RestoresPrefix r d w → 2*d+2 ≤ r-a := by
  let p (i : Fin (2*r-1)) : Int := if i.val ≤ r then
      (if i.val < a then (i.val:Int) else (i.val:Int)+2*r)
    else (a:Int)+2*r-2-i.val
  refine ⟨p,⟨?_,by intro s hs; omega⟩,⟨by omega,top,?_,?_,?_⟩,?_⟩
  · intro i j eq; apply Fin.ext; dsimp [p] at eq; intervals
  · intro i j hi lt; dsimp [p]; intervals
  · intro i j lo hi lt; dsimp [p]; intervals
  · intro i j hi hj; dsimp [p]; intervals
  intro m d mpos mmax dpos w iso av restored
  obtain ⟨a',slack,_,_,inc,dec,rank⟩ := restored
  let F := Fin (m+(2*r-1))
  have oldCmp (i j : F) (hi : m ≤ i.val) (hj : m ≤ j.val) :
      w i < w j ↔ p ⟨i.val-m,by have := i.isLt; omega⟩ < p ⟨j.val-m,by have := j.isLt; omega⟩ := by
    have aux (x : F) (hx : m ≤ x.val) : (⟨m+(x.val-m),by have := x.isLt; omega⟩ : F) = x :=
      Fin.ext (by dsimp; omega)
    simpa only [aux i hi,aux j hj] using
      (iso ⟨i.val-m,by have := i.isLt; omega⟩ ⟨j.val-m,by have := j.isLt; omega⟩).symm
  have P (i j : F) (lo : m ≤ i.val) (lt : i<j) (hi : j.val ≤ m+r) : w i<w j := by
    change i.val < j.val at lt
    apply (oldCmp i j lo (by omega)).mpr
    dsimp [p]; intervals
  have PQ (i j : F) (lo : m ≤ i.val) (hi : i.val < m+a) (ip : i.val ≤ m+r)
      (jl : m+r < j.val) : w i < w j := by
    apply (oldCmp i j lo (by omega)).mpr
    have := j.isLt
    dsimp [p,F] at *; intervals
  have S (i j : F) (hi : j.val≤r) (lt : i<j) := Int.neg_lt_neg_iff.mp (inc i j hi lt)
  have T (i j : F) (lo : r+1≤i.val) (hi : j.val<2*r-1) (lt : i<j) :=
    Int.neg_lt_neg_iff.mp (dec i j lo hi lt)
  have low (i j : F) (lo : a' ≤ i.val) (hi : i.val≤r) (pivot : j.val=r+1) : w i<w j := by
    have h := rank i j hi pivot
    simp only [Int.neg_lt_neg_iff] at h
    have ne : w i ≠ w j := fun e => (show i≠j by
      intro eq; have := congrArg Fin.val eq; omega) (av.1 e)
    omega
  by_cases short : m < r
  · let i : F := ⟨m,by omega⟩
    let j : F := ⟨m+1,by omega⟩
    have lt : i<j := by change m<m+1; omega
    have := P i j (by dsimp [i]; omega) lt (by dsimp [j]; omega)
    have := S i j (by dsimp [j]; omega) lt
    omega
  by_cases full : m=2*r-1
  · exact False.elim (sharp_at_full hr full (by omega) w av P S T low)
  apply Classical.byContradiction
  intro no
  let b := min (r-1) (m-a')
  let s := m-b
  have align : s+b=m := by dsimp [s,b]; omega
  apply worst_window (s := s) (b := b) (a := a) (by omega) (by dsimp [b]; omega)
    hr ha (by dsimp [b]; omega) w av
  · simpa only [align] using P
  · intro i j ilo ihi jlo jhi
    rw [align] at ihi jlo jhi
    let t : F := ⟨r+1,by omega⟩
    let h : F := ⟨m,by omega⟩
    have after := P h j (by dsimp [h]; omega) jlo jhi
    by_cases first : i.val ≤ r
    · have small := low i t (by dsimp [s,b] at ilo; omega) first rfl
      by_cases eq : m=r
      · by_cases jt : j=t
        · simpa [jt] using small
        · have ne : j.val ≠ r+1 := fun e => jt (Fin.ext e)
          have := P t j (by dsimp [t]; omega) (by change r+1<j.val; omega) jhi
          omega
      · by_cases th : t=h
        · rw [th] at small; omega
        · have ne : r+1 ≠ m := fun e => th (Fin.ext e)
          have := T t h (by dsimp [t]; omega) (by dsimp [h]; omega) (by change r+1<m; omega)
          omega
    · have := T i h (by omega) (by dsimp [h]; omega) ihi
      omega
  · intro i j lo hi ip jl _
    exact PQ i j (by omega) (by omega) (by omega) (by omega)

#print axioms no_pairInvolution_of_small_partners
#print axioms no_pairInvolution_of_isolated
#print axioms no_pairInvolution_of_independent_gt_half
#print axioms no_pairInvolution_of_odd_components
#print axioms no_cover_iff_no_pairInvolution
#print axioms avoiding_orderIso
#print axioms avoiding_neg
#print axioms avoiding_rev_neg
#print axioms attach_wings_avoids
#print axioms five_block_core_avoids
#print axioms seven_block_lower_bound
#print axioms nine_block_lower_bound
#print axioms f7_lower_bound_94
#print axioms f8_lower_bound_131
#print axioms upper_prepend_step
#print axioms final_prepend_step
#print axioms improved_iterated_lower_bound
#print axioms scalar_extension_worst_case

end TightPairings
