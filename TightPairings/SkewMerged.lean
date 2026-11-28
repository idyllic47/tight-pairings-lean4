import TightPairings.IteratedBounds
import TightPairings.PeriodicStructure

/-! # Record walks and skew-merged sequences -/

namespace TightPairings

def Earlier (H : Nat → Int) (m T : Nat) : Prop :=
  ∀ t, m ≤ t → t ≤ T → ∃ i, i < t ∧ t ≤ i+m ∧ H i < H t

def UnitBound (H : Nat → Int) : Prop :=
  ∀ i j : Nat, i ≤ j → H j-H i ≤ (j: Int)-i ∧ H i-H j ≤ (j: Int)-i

private theorem tail_rise {r T : Nat} {H : Nat → Int} (_hr : 0 < r)
    (unit : UnitBound H) (higher : Earlier (fun t => -H t) (2*r) T)
    (a : Nat) (ha : 2*r ≤ a) :
    ∀ t, a ≤ t → t ≤ T → H t - H a < r := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro hat ht
    apply Classical.byContradiction
    intro bad
    obtain ⟨d,dt,near,high⟩ := higher t (by omega) ht
    by_cases ad : a ≤ d
    · have e := ih d dt ad (by omega)
      try dsimp at high
      omega
    · obtain ⟨_,v⟩ := unit d a (by omega)
      obtain ⟨w,_⟩ := unit a t hat
      try dsimp at high
      omega

private theorem descend {H : Nat → Int} {m T : Nat} (prev : Earlier H m T) :
    ∀ k t, m+k*m ≤ t → t ≤ T →
      ∃ j, m ≤ j ∧ j ≤ t ∧ H j + (k : Int) ≤ H t := by
  intro k
  induction k with
  | zero =>
    intro t h _
    exact ⟨t,by omega,by omega,by omega⟩
  | succ k ih =>
    intro t h ht
    rw [Nat.succ_mul] at h
    obtain ⟨i,lt,near,less⟩ := prev t (by omega) ht
    obtain ⟨j,mj,ji,hj⟩ := ih i (by omega) (by omega)
    exact ⟨j,mj,by omega,by omega⟩

theorem record_time_bound {H : Nat → Int} {r T : Nat} (hr : 0 < r)
    (unit : UnitBound H) (lower : Earlier H (2*r) T)
    (higher : Earlier (fun t => -H t) (2*r) T) :
    T < (2 + (r-1)/2)*(2*r) := by
  apply Classical.byContradiction
  intro small
  have big : (2 + (r-1)/2)*(2*r) ≤ T := by omega
  let k := (r-1)/2+1
  have room : 2*r+k*(2*r) ≤ T := by
    have eq : 2+(r-1)/2 = k+1 := by dsimp [k]; omega
    rw [eq,Nat.succ_mul] at big
    omega
  obtain ⟨i,mi,it,li⟩ := descend lower k T room (by omega)
  obtain ⟨j,mj,jt,hj⟩ := descend higher k T room (by omega)
  try dsimp at hj
  have negUnit : UnitBound (fun t => -H t) := by
    intro a b ab
    obtain ⟨p,q⟩ := unit a b ab
    dsimp
    omega
  have flip : Earlier (fun t => -(-H t)) (2*r) T := by simpa using lower
  by_cases ij : i ≤ j
  · have e := tail_rise hr unit higher i mi j ij jt
    dsimp [k] at *
    omega
  · have e := tail_rise (H := fun t => -H t) hr negUnit flip j mj i (by omega) it
    dsimp [k] at *
    omega

private theorem ballot {r : Nat} (H : Nat → Int) (a : Fin (2*r) → Int) (R : Int → Int → Prop)
    (zero : H 0=0) (nn : ∀ j, j≤2*r → 0≤H j)
    (unit : ∀ j, j<2*r → H (j+1)=H j+1 ∨ H (j+1)=H j-1)
    (edge : ∀ i j : Fin (2*r), i<j → H (i.val+1)=H i.val+1 → R (a i) (a j)) :
    PairInvolution R a := by
  let B (i : Nat) := min (H i) ((2*r : Nat)- (i:Int))
  let op (i : Nat) := decide (B i < B (i+1))
  have parity (i : Nat) (hi : i≤2*r) : (H i - (i:Int))%2=0 := by
    induction i with
    | zero => simp [zero]
    | succ i ih =>
      have q := ih (by omega)
      rcases unit i (by omega) with h|h <;> rw [h] <;> omega
  have step (i : Nat) (hi : i<2*r) : B (i+1)=B i+(if op i then 1 else -1) := by
    have q := parity i (by omega)
    rcases unit i hi with h|h <;> simp [op,B,h] <;> split <;> omega
  have b0 : B 0=0 := by simp [B,zero]; omega
  obtain ⟨m,hm⟩ := stack_matching op B 0 (2*r) [] (by simp) (by simp)
    (by simp [b0]) (by omega) (by have := nn (2*r) (by omega); simp [B]; omega) (by intro j _ hj; dsimp [B]; have := nn j hj; omega)
    (by intro j _ hj; exact step j hj)
  have prop (i : Fin (2*r)) := hm i.val (by simp [i.isLt])
  let f (i : Fin (2*r)) : Fin (2*r) := ⟨m i.val,by have p := (prop i).1; simpa using p⟩
  refine ⟨f,fun i => ?_⟩
  obtain ⟨_,inv,dir⟩ := prop i
  refine ⟨Fin.ext inv,?_,?_⟩
  · intro eq; have eqv := congrArg Fin.val eq
    dsimp [f] at eqv
    rcases dir with h|h <;> omega
  · intro lt
    apply edge i (f i) lt
    change i.val<m i.val at lt
    have up : op i.val=true := by rcases dir with h|h; exact h.2.1; omega
    have inc : B i.val < B (i.val+1) := of_decide_eq_true up
    rcases unit i.val i.isLt with h|h
    · exact h
    · dsimp [B] at inc; omega

private theorem reversePair {n : Nat} {a : Fin n → Int} {R : Int → Int → Prop}
    (p : PairInvolution R (fun i => a i.rev)) : PairInvolution (fun x y => R y x) a := by
  obtain ⟨f,h⟩ := p
  refine ⟨fun i => (f i.rev).rev,fun i => ?_⟩
  obtain ⟨inv,ne,edge⟩ := h i.rev
  refine ⟨by simp [inv],fun e => ne (by simpa using congrArg Fin.rev e),?_⟩
  intro lt
  have less : f i.rev < i.rev := by simpa using (Fin.rev_lt_rev.mpr lt)
  have g := (h (f i.rev)).2.2 (by simpa [inv] using less)
  simpa [inv] using g

theorem good_window_of_reverse {r : Nat} {a : Fin (2*r) → Int}
    (p : IsGoodWindow (fun i => a i.rev)) : IsGoodWindow a := by
  rw [good_iff_pairInvolution] at p ⊢
  rcases p with h|h
  · exact .inr (reversePair h)
  · exact .inl (reversePair h)

def Walk (H : Nat → Int) := ∀ i, H (i+1)=H i+1 ∨ H (i+1)=H i-1

private theorem walkUnit {H : Nat → Int} (w : Walk H) : UnitBound H := by
  intro i j ij
  induction j with
  | zero =>
    have e : i=0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i; simp
    · have p := ih (by omega)
      rcases w j with h|h <;> omega

def Avoid (r n : Nat) (a : Nat → Int) :=
  ∀ s, s+2*r≤n → ¬ IsGoodWindow (fun i => a (s+i.val) : Fin (2*r) → Int)

private theorem earlier_of_avoids {r n : Nat} {a H : Nat → Int}
    (w : Walk H) (avoid : Avoid r n a) (R : Int → Int → Prop)
    (useR : ∀ v : Fin (2*r) → Int, PairInvolution R (fun i => v i.rev) → IsGoodWindow v)
    (records : ∀ i j, i<j → j<n → H (j+1)=H j+1 → R (a j) (a i)) :
    Earlier (fun t => -H t) (2*r) n := by
  intro t ht hn
  apply Classical.byContradiction
  intro no
  let s := t-2*r
  let G (i : Nat) := H t-H (t-i)
  let v (i : Fin (2*r)) := a (s+i.val)
  apply avoid s (by dsimp [s]; omega)
  apply useR v
  apply ballot G
  · simp [G]
  · intro j hj; dsimp [G]
    by_cases eq : j=0
    · simp [eq]
    · by_cases h : H t ≥ H (t-j)
      · omega
      · exfalso; exact no ⟨t-j,by omega,by omega,by dsimp; omega⟩
  · intro j hj
    have e : t-(j+1)+1=t-j := by omega
    have p := w (t-(j+1)); rw [e] at p
    dsimp [G]; omega
  · intro i j hij up
    have hi := i.isLt
    have hj := j.isLt
    change i.val<j.val at hij
    have ei : s+i.rev.val=t-(i.val+1) := by dsimp [s,Fin.rev]; omega
    have ej : s+j.rev.val=t-(j.val+1) := by dsimp [s,Fin.rev]; omega
    change R (a (s+i.rev.val)) (a (s+j.rev.val))
    rw [ei,ej]
    apply records _ _ (by omega) (by omega)
    have e : t-(i.val+1)+1=t-i.val := by omega
    rw [e]; dsimp [G] at up; omega

/-- Each new value is a strict record high or low, as specified by the Boolean label. -/
def RecordSeq (n : Nat) (a : Nat → Int) (op : Nat → Bool) :=
  ∀ i j, i<j → j<n → (if op j then a i<a j else a j<a i)

def recordHeight (op : Nat → Bool) : Nat → Int
  | 0 => 0
  | i+1 => recordHeight op i + if op i then 1 else -1

theorem record_avoiding_bound {r n : Nat} {a op} (hr : 0<r)
    (rec' : RecordSeq n a op) (avoid : Avoid r n a) :
    n < (2+(r-1)/2)*(2*r) := by
  let H := recordHeight op
  have w : Walk H := by intro i; dsimp [H,recordHeight]; cases op i <;> simp <;> omega
  have neg : Walk (fun j => -H j) := by intro i; rcases w i with h|h <;> dsimp <;> omega
  apply record_time_bound (H:=H) hr (walkUnit w)
  · have p := earlier_of_avoids neg avoid (· < ·) (fun v m => (good_iff_pairInvolution v).mpr (.inr (reversePair m))) (by
      intro i j ij jn step
      have q := rec' i j ij jn
      dsimp [H,recordHeight] at step
      cases h : op j <;> simp [h] at q step <;> omega)
    simpa using p
  · apply earlier_of_avoids w avoid (· > ·) (fun v m => (good_iff_pairInvolution v).mpr (.inl (reversePair m)))
    intro i j ij jn step
    have q := rec' i j ij jn
    change recordHeight op j + (if op j then 1 else -1) = recordHeight op j +1 at step
    cases h : op j <;> simp [h] at q step <;> omega

/-- A coloring into one increasing subsequence and one decreasing subsequence. -/
def IsSkewMerged {n : Nat} (a : Fin n → Int) :=
  ∃ c : Fin n → Bool, ∀ i j : Fin n, i<j →
    (c i=true → c j=true → a i<a j) ∧ (c i=false → c j=false → a j<a i)

theorem skew_merged_upper_bound {r n : Nat} (hr : 0<r) (a : Fin n → Int)
    (skew : IsSkewMerged a) (avoid : IsAvoidingSeq r a) :
    n ≤ 2*((2+(r-1)/2)*(2*r)-1) := by
  classical
  obtain ⟨color,chains⟩ := skew
  let v (i : Nat) := if h : i<n then a ⟨i,h⟩ else 0
  let c (i : Nat) := if h : i<n then color ⟨i,h⟩ else false
  have ch (i j : Nat) (ij : i<j) (jn : j<n) :
      (c i=true → c j=true → v i<v j) ∧ (c i=false → c j=false → v j<v i) := by
    simpa [c,v,jn,show i<n by omega] using chains ⟨i,by omega⟩ ⟨j,jn⟩ ij
  have inj (i j : Nat) (hi : i<n) (hj : j<n) (e : v i=v j) : i=j := by
    simpa using congrArg Fin.val (avoid.1 (by simpa [v,hi,hj] using e : a ⟨i,hi⟩=a ⟨j,hj⟩))
  have av : Avoid r n v := by
    intro s h good
    apply avoid.2 s h
    have eq : window a r s h = (fun i : Fin (2*r) => v (s+i.val)) := by
      funext i; have := i.isLt; simp [v,window,show s+i.val<n by omega]
    rwa [eq]
  let cross (k : Nat) := ∃ x y : Nat, x<k ∧ y<k ∧ c x=true ∧ c y=false ∧ v y<v x
  have split : ∃ k, k≤n ∧
      (∀ i j, i<k → j<k → c i=true → c j=false → v i<v j) ∧
      (∀ i j, k≤i → k≤j → i<n → j<n → c i=true → c j=false → v j<v i) := by
    have uncross (k : Nat) (kn : k≤n) (no : ¬cross k) (i j : Nat)
        (ik : i<k) (jk : j<k) (ci : c i=true) (cj : c j=false) : v i<v j := by
      have ne : v i≠v j := by
        intro e
        have eq := inj i j (by omega) (by omega) e
        simp_all
      have no' : ¬v j<v i := fun h => no ⟨i,j,ik,jk,ci,cj,h⟩
      omega
    by_cases hn : cross n
    · obtain ⟨m,hm,least⟩ := least_witness cross n hn
      have hmn : m≤n := Nat.le_of_not_gt (fun gt => least n gt hn)
      obtain ⟨x,y,xm,ym,cx,cy,vy⟩ := hm
      refine ⟨m-1,by omega,uncross _ (by omega) (least _ (by omega)),?_⟩
      intro i j hi hj ib jb ci cj
      have l : v x≤v i := by
        by_cases eq : x=i
        · simp [eq]
        · exact Int.le_of_lt ((ch x i (by omega) ib).1 cx ci)
      have u : v j≤v y := by
        by_cases eq : y=j
        · simp [eq]
        · exact Int.le_of_lt ((ch y j (by omega) jb).2 cy cj)
      omega
    · exact ⟨n,by omega,uncross n (by omega) hn,by intros; omega⟩
  obtain ⟨k,kn,l,u⟩ := split
  have left : RecordSeq k (fun i => v (k-1-i)) (fun i => !(c (k-1-i))) := by
    intro i j ij jk
    let x := k-1-j
    let y := k-1-i
    have xy : x<y := by dsimp [x,y]; omega
    have yk : y<k := by dsimp [y]; omega
    change if !(c x) then v y<v x else v x<v y
    cases hx : c x <;> cases hy : c y <;> simp only [Bool.not_false,Bool.not_true,ite_true,ite_false,Bool.false_eq_true]
    · exact (ch x y xy (by omega)).2 hx hy
    · exact l y x yk (by omega) hy hx
    · exact l x y (by omega) yk hx hy
    · exact (ch x y xy (by omega)).1 hx hy
  have right : RecordSeq (n-k) (fun i => v (k+i)) (fun i => c (k+i)) := by
    intro i j ij jb
    cases hi : c (k+i) <;> cases hj : c (k+j) <;> simp [hj]
    · exact (ch (k+i) (k+j) (by omega) (by omega)).2 hi hj
    · exact u (k+j) (k+i) (by omega) (by omega) (by omega) (by omega) hj hi
    · exact u (k+i) (k+j) (by omega) (by omega) (by omega) (by omega) hi hj
    · exact (ch (k+i) (k+j) (by omega) (by omega)).1 hi hj
  have la := record_avoiding_bound hr left (by
    intro s h p
    let t := k-s-2*r
    apply av t (by dsimp [t];omega)
    apply good_window_of_reverse
    have eq : (fun i : Fin (2*r) => v (t+i.rev.val)) = (fun i : Fin (2*r) => v (k-1-(s+i.val))) := by
      funext i; congr 1; have := i.isLt; dsimp [t,Fin.rev];omega
    rwa [eq])
  have ra := record_avoiding_bound hr right (by
    intro s h p
    exact av (k+s) (by omega) (by simpa only [Nat.add_assoc] using p))
  omega

theorem beyond_skew_merged (r : Nat) (hr : 93≤r) :
    ∃ a : Fin (2*r*r+7*r+7-96-r%2) → Int, IsAvoidingSeq r a ∧ ¬IsSkewMerged a := by
  obtain ⟨a,ha⟩ := improved_iterated_lower_bound r 4 (by decide) (by omega)
  refine ⟨a,ha,fun sk => ?_⟩
  have up := skew_merged_upper_bound (by omega : 0<r) a sk ha
  change 2*r*r+7*r+7-96-r%2 ≤ 2*((2+(r-1)/2)*(2*r)-1) at up
  have bound := Nat.mul_le_mul_right (2*r) (show 2*(2+(r-1)/2)≤r+3 by omega)
  rw [Nat.mul_assoc,Nat.add_mul r 3,show r*(2*r)=2*r*r by ac_rfl] at bound
  omega

theorem skew_merged_lower_bound (r : Nat) (hr : 3 ≤ r) :
    ∃ a : Fin (2*r*r-3*r+3-r%2) → Int, IsSkewMerged a ∧ IsAvoidingSeq r a := by
  obtain ⟨a,av,c,h⟩ := general_lower_bound_signed_distance r hr
  refine ⟨a, ⟨fun i => decide (a i = (i.val : Int)-c), ?_⟩, av⟩
  intro i j ij
  have := h i
  have := h j
  change i.val < j.val at ij
  constructor <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

#print axioms record_time_bound
#print axioms record_avoiding_bound
#print axioms skew_merged_upper_bound
#print axioms skew_merged_lower_bound
#print axioms beyond_skew_merged
#print axioms good_window_of_reverse

end TightPairings
