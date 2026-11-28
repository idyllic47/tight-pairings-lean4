import TightPairings.PeriodicStructure

/-! # Monotone chain covers and periodic avoiding cycles -/

namespace TightPairings

def LocalPeriodicRat (r L : Nat) (a : Nat → Rat) : Prop :=
  ∀ t (i j : Fin (2*r)), a (t+i.val) < a (t+j.val) ↔ a (t+L+i.val) < a (t+L+j.val)

private theorem ratTrans {a b c : Rat} (p : a<b) (q : b<c) : a<c := by
  apply Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt p) (Rat.le_of_lt q))
  intro eq; subst c; exact (Rat.lt_iff_le_and_not_ge.mp p).2 (Rat.le_of_lt q)
private def EventuallyLE {ι : Type} (v : ι → Int → Rat) (i j : ι) (h : Int) :=
  ∃ K : Int, ∀ k, K≤k → v i k ≤ v j (k+h)

private def EventuallyLT {ι : Type} (v : ι → Int → Rat) (i j : ι) (h : Int) :=
  ∃ K : Int, ∀ k, K≤k → v i k < v j (k+h)

private theorem eventual_refl {ι} (v : ι → Int → Rat) (i) : EventuallyLE v i i 0 :=
  ⟨0,fun k _ => by simp⟩

private theorem eventual_add {ι} {v : ι → Int → Rat} {i j l x y}
    (a : EventuallyLE v i j x) (b : EventuallyLE v j l y) : EventuallyLE v i l (x+y) := by
  obtain ⟨A,ha⟩ := a; obtain ⟨B,hb⟩ := b
  exact ⟨max A (B-x),fun k hk => by
    rw [← Int.add_assoc]; exact Rat.le_trans (ha k (by omega)) (hb _ (by omega))⟩

private theorem eventual_repeat {ι} {v : ι → Int → Rat} {i h}
    (e : EventuallyLE v i i h) (n : Nat) : EventuallyLE v i i (n*h) := by
  induction n with
  | zero => simpa using eventual_refl v i
  | succ n ih => simpa [Int.add_mul] using eventual_add ih e

private theorem eventual_sign {ι} {v : ι → Int → Rat} (i : ι)
    (sep : ∀ h : Int, h≠0 → ∀ K : Int, ∃ k, K≤k ∧ v i k≠v i (k+h)) :
    ∃ b, ∀ h, EventuallyLE v i i h → 0≤signed b h := by
  by_cases pos : ∃ p, 0<p ∧ EventuallyLE v i i p
  · obtain ⟨p,hp,ep⟩ := pos
    refine ⟨true,fun h eh => ?_⟩
    change 0≤h
    apply Classical.byContradiction; intro neg
    have m : (((-h-1).toNat:Nat):Int) = -h-1 := by omega
    have n : ((p.toNat:Nat):Int) = p := by omega
    have rev := eventual_add (eventual_repeat ep (-h-1).toNat) (eventual_repeat eh p.toNat)
    rw [m,n,show (-h-1)*p + p*h = -p by grind] at rev
    obtain ⟨A,ha⟩ := ep; obtain ⟨B,hb⟩ := rev
    obtain ⟨k,hk,ne⟩ := sep p (by omega) (max A (B-p))
    have := ha k (by omega)
    have b := hb (k+p) (by omega)
    rw [show k+p+-p=k by omega] at b; exact (ne (Rat.le_antisymm (ha k (by omega)) b)).elim
  · exact ⟨false,fun h eh => by change 0 ≤ -h; by_cases p : 0<h
                                · exact False.elim (pos ⟨h,p,eh⟩)
                                · omega⟩

private theorem eventual_normal_form {L : Nat} (hL : 0<L) (v : Fin L → Int → Rat)
    (sep : ∀ i (h : Int), h≠0 → ∀ K : Int, ∃ k, K≤k ∧ v i k≠v i (k+h)) :
    ∃ D : LayeredDrift L, ∀ i j x, EventuallyLT v i j x →
      D.layer i<D.layer j ∨ (D.layer i=D.layer j ∧
        D.offset i < D.offset j + signed (D.sign j) (L*x)) := by
  classical
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let reach (i j : Fin L) := ∃ h, EventuallyLE v i j h
  have refl (i) : reach i i := ⟨0,eventual_refl v i⟩
  have trans {i j k} (p : reach i j) (q : reach j k) : reach i k := by
    obtain ⟨x,hx⟩ := p; obtain ⟨y,hy⟩ := q; exact ⟨_,eventual_add hx hy⟩
  let comp (i j : Fin L) := reach i j ∧ reach j i
  let root (i : Fin L) := Classical.epsilon (comp i)
  have same (i) : comp i (root i) := Classical.epsilon_spec ⟨i,refl i,refl i⟩
  have root_eq {i j} (ij : reach i j) (ji : reach j i) : root i=root j := by
    apply congrArg Classical.epsilon; funext k; apply propext
    exact ⟨fun ⟨a,b⟩ => ⟨trans ji a,trans b ij⟩,fun ⟨a,b⟩ => ⟨trans ij a,trans b ji⟩⟩
  let rank (i : Fin L) := (List.finRange L).countP (fun j => decide (reach j i))
  have rank_eq {i j} (ij : reach i j) (ji : reach j i) : rank i=rank j := by
    unfold rank; congr 1; funext k; simp only [decide_eq_decide]; exact ⟨fun h => trans h ij,fun h => trans h ji⟩
  let layer (i : Fin L) := rank i * L + (root i).val
  have layer_root {i j} (eq : layer i=layer j) : root i=root j := by
    apply Fin.ext
    have congr := congrArg (·%L) eq
    simpa [layer,Nat.mod_eq_of_lt (root i).isLt,Nat.mod_eq_of_lt (root j).isLt] using congr
  let sign (i : Fin L) := (eventual_sign i (sep i)).choose
  have sign_ok i := (eventual_sign i (sep i)).choose_spec
  let b (i : Fin L) := sign (root i)
  let P (i : Fin L) (z : Int) := EventuallyLE v (root i) i (signed (b i) z)
  have exists_min i : ∃ m, P i m ∧ ∀ z, P i z → m≤z := by
    obtain ⟨f,hf⟩ := (same i).2
    obtain ⟨g,hg⟩ := (same i).1
    apply int_minimum
    · exact ⟨signed (b i) f,by simpa only [P,signed_twice] using hf⟩
    · refine ⟨-signed (b i) g,fun z hz => ?_⟩
      have h := sign_ok (root i) _ (eventual_add hz hg)
      change 0≤signed (b i) (signed (b i) z+g) at h
      rw [signed_add,signed_twice] at h; omega
  let dist (i : Fin L) := (exists_min i).choose
  let shift (i : Fin L) := signed (b i) (dist i)
  let precedes (i j : Fin L) := EventuallyLT v i j (shift j-shift i)
  have irr i : ¬ precedes i i := by
    rintro ⟨K,h⟩
    have := h K (Int.le_refl _); simp at this
  have tr {i j k} (p : precedes i j) (q : precedes j k) : precedes i k := by
    obtain ⟨A,ha⟩ := p; obtain ⟨B,hb⟩ := q
    refine ⟨max A (B-(shift j-shift i)),fun t ht => ?_⟩
    have h := ratTrans (ha t (by omega)) (hb _ (by omega))
    rwa [show t+(shift j-shift i)+(shift k-shift j)=t+(shift k-shift i) by omega] at h
  let tie (i : Fin L) := (List.finRange L).countP (fun j => decide (precedes j i))
  have small (i) : tie i<L := by
    have le := List.countP_le_length (p := fun j => decide (precedes j i)) (l := List.finRange L)
    have ne : tie i ≠ (List.finRange L).length := fun eq => irr i (by
      have := List.countP_eq_length.mp eq i (by simp); simpa using this)
    simp only [List.length_finRange] at le ne; change (List.finRange L).countP _ < L; dsimp [tie] at ne; omega
  have tie_lt {i j} (h : precedes i j) : tie i<tie j := by
    apply count_strict
    · intro k _ hk; simp at hk ⊢; exact tr hk h
    · exact ⟨i,by simp,by simpa using h,by simp [irr]⟩
  let offset (i : Fin L) : Int := -(L:Int)*dist i + tie i
  refine ⟨⟨layer,offset,b,fun i j eq => congrArg sign (layer_root eq)⟩,fun i j x ex => ?_⟩
  have wx : EventuallyLE v i j x := by obtain ⟨K,h⟩ := ex; exact ⟨K,fun k hk => Rat.le_of_lt (h k hk)⟩
  have ij : reach i j := ⟨x,wx⟩
  by_cases ji : reach j i
  · have er := root_eq ij ji
    have eb : b i=b j := congrArg sign er
    refine .inr ⟨by simp [layer,er,rank_eq ij ji],?_⟩
    have firstPath := (exists_min i).choose_spec.1
    change EventuallyLE v (root i) i (shift i) at firstPath
    have path := eventual_add firstPath wx
    rw [er] at path
    have ge := (exists_min j).choose_spec.2 (dist i+signed (b j) x) (by
      simpa only [P,signed_add,signed_twice,← eb,shift] using path)
    change dist j≤dist i+signed (b j) x at ge
    have scale : signed (b j) ((L:Int)*x)=(L:Int)*signed (b j) x := by cases b j <;> simp [signed] <;> grind
    change offset i < offset j + signed (b j) ((L:Int)*x)
    rw [scale]
    by_cases eq : dist j=dist i+signed (b j) x
    · have sh : shift j-shift i=x := by simp [shift,eq,signed_add,signed_twice,eb]; omega
      have ht := tie_lt (i := i) (j := j) (by simpa only [precedes,sh] using ex)
      dsimp [offset]; rw [eq]; grind
    · have le : dist j+1≤dist i+signed (b j) x := by omega
      have mul := Int.mul_le_mul_of_nonneg_left le (show 0≤(L:Int) by omega)
      have ti := small i
      dsimp [offset]; simp only [Int.mul_add,Int.mul_one] at mul; grind
  · left
    have strict : rank i<rank j := by
      apply count_strict
      · intro k _ hk; simp at hk ⊢; exact trans hk ij
      · exact ⟨j,by simp,by simp [refl],by simp [ji]⟩
    have le := Nat.mul_le_mul_right L (show rank i+1≤rank j from strict)
    simp only [Nat.add_mul,Nat.one_mul] at le
    change layer i<layer j; dsimp [layer]; have := (root i).isLt; omega

private theorem periodic_shift {r L} {a : Nat → Rat} (per : LocalPeriodicRat r L a)
    (s k : Nat) (i j : Fin (2*r)) (h : a (s+i.val)<a (s+j.val)) :
    a (s+k*L+i.val)<a (s+k*L+j.val) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa [Nat.succ_mul,Nat.add_assoc] using (per (s+k*L) i j).mp ih

theorem closed_walk_layered_normal_form_rat {r L : Nat} (hL : 1≤L) (a : Nat → Rat)
    (inj : Function.Injective a) (per : LocalPeriodicRat r L a) :
    ∃ D : LayeredDrift L, ∀ t u : Nat, t<u → u-t<2*r →
      (a t<a u ↔ D.LayeredLt t u) := by
  let v (i : Fin L) (k : Int) : Rat := a ((k*L+i.val).toNat)
  have pos : (0:Int)<L := by omega
  have sep (i : Fin L) (h : Int) (ne : h≠0) (K : Int) :
      ∃ k, K≤k ∧ v i k≠v i (k+h) := by
    let k := max K (max 0 (-h))
    have p : 0≤k := by dsimp [k]; omega
    have q : 0≤k+h := by dsimp [k]; omega
    refine ⟨k,by dsimp [k]; omega,fun e => ?_⟩
    have eq := inj e
    change (k*L+i.val).toNat=((k+h)*L+i.val).toNat at eq
    have p' := Int.mul_nonneg p (Int.le_of_lt pos)
    have q' := Int.mul_nonneg q (Int.le_of_lt pos)
    have mul : k*(L:Int)=(k+h)*L := by omega
    have eq' := Int.eq_of_mul_eq_mul_right (show (L:Int)≠0 by omega) mul
    omega
  obtain ⟨D,ord⟩ := eventual_normal_form hL v sep
  let row (t : Nat) : Int := (t:Int)/L
  let col (t : Nat) := phase hL (t:Int)
  have reconstruct (t : Nat) : row t * L + (col t).val = (t:Int) := by
    have e := Int.emod_add_mul_ediv (t:Int) (L:Int)
    have nn := Int.emod_nonneg (t:Int) (show (L:Int)≠0 by omega)
    dsimp [row,col,phase]; rw [Int.mul_comm]; omega
  have edge (s : Nat) (i j : Fin (2*r)) (lt : a (s+i.val)<a (s+j.val)) :
      D.LayeredLt (s+i.val:Nat) (s+j.val:Nat) := by
    let t := s+i.val
    let u := s+j.val
    let h := row u-row t
    have ev : EventuallyLT v (col t) (col u) h := by
      refine ⟨row t,fun k hk => ?_⟩
      let n := (k-row t).toNat
      have kn : (n:Int)=k-row t := by dsimp [n]; omega
      have key (z : Nat) : ((row z+n)*L+(col z).val).toNat = z+n*L := by
        rw [Int.add_mul,Int.add_right_comm,reconstruct]
        change ((z+n*L:Nat):Int).toNat=z+n*L
        rfl
      have e : k=row t+n := by omega
      have f : k+h=row u+n := by dsimp [h]; omega
      change a ((k*L+(col t).val).toNat)<a (((k+h)*L+(col u).val).toNat)
      rw [f,e,key,key]; simpa [t,u,Nat.add_right_comm] using periodic_shift per s n i j lt
    rcases ord _ _ _ ev with lower | ⟨equal,off⟩
    · exact ⟨hL,.inl lower⟩
    refine ⟨hL,.inr ⟨equal,.inl ?_⟩⟩
    have eb := D.sign_const _ _ equal
    change D.offset (col t) + (if D.sign (col t) then (L:Int) else -L) * row t <
      D.offset (col u) + (if D.sign (col u) then (L:Int) else -L) * row u
    rw [eb]; cases b : D.sign (col u) <;> simp [signed,h,b,Int.mul_sub] at off ⊢ <;> grind
  refine ⟨D, fun t u lt dist => ?_⟩
  let i : Fin (2*r) := ⟨0,by omega⟩
  let j : Fin (2*r) := ⟨u-t,dist⟩
  have align : t+j.val=u := by dsimp [j]; omega
  constructor
  · intro e; simpa only [align,i,Nat.add_zero] using edge t i j (by simpa [i,align] using e)
  · intro h; apply Classical.byContradiction; intro no
    have ne : a t≠a u := fun e => by have := inj e; omega
    have rev := edge t j i (by simp only [align,i,Nat.add_zero]; exact Rat.lt_of_le_of_ne (Rat.not_lt.mp no) (Ne.symm ne))
    simp only [align,i,Nat.add_zero] at rev
    exact layer_irrefl D _ (layer_trans D h rev)

private theorem belowAll (v : Nat → Rat) (n : Nat) : ∃ x : Rat, ∀ i, i<n → x<v i := by
  induction n with
  | zero => exact ⟨0,by intros;omega⟩
  | succ n ih =>
    obtain ⟨x,h⟩ := ih
    refine ⟨min x (v n)-1,fun i hi => ?_⟩
    by_cases e : i=n
    · subst i;grind
    · have := h i (by omega);grind

private theorem gap (v : Nat → Rat) (p : Rat) (n : Nat) :
    ∃ x : Rat, p<x ∧ ∀ i, i<n → p<v i → x<v i := by
  induction n with
  | zero => exact ⟨p+1,by grind,by intros;omega⟩
  | succ n ih =>
    obtain ⟨x,px,h⟩ := ih
    by_cases small : p<v n
    · refine ⟨(p+min x (v n))/2,by grind,fun i hi lt => ?_⟩
      by_cases e : i=n
      · subst i;grind
      · have := h i (by omega) lt;grind
    · refine ⟨x,px,fun i hi lt => h i (by by_cases e : i=n <;> grind) lt⟩

private theorem maximal (P : Nat → Prop) (v : Nat → Rat) (t : Nat) :
    (∀ i, i<t → ¬P i) ∨ ∃ k, k<t ∧ P k ∧ ∀ i, i<t → P i → v i≤v k := by
  induction t with
  | zero => left; intros;omega
  | succ t ih =>
    by_cases h : P t
    · rcases ih with no|⟨k,kt,ok,high⟩
      · exact .inr ⟨t,by omega,h,by intro i it pi; by_cases e : i=t <;> grind⟩
      · by_cases cmp : v k≤v t
        · exact .inr ⟨t,by omega,h,by intro i it pi; by_cases e : i=t <;> grind⟩
        · exact .inr ⟨k,by omega,ok,by intro i it pi; by_cases e : i=t <;> grind⟩
    · rcases ih with no|⟨k,kt,ok,high⟩
      · exact .inl (by intro i hi; by_cases e : i=t <;> grind)
      · exact .inr ⟨k,by omega,ok,by intro i it pi; by_cases e : i=t <;> grind⟩

private theorem fresh (P Q : Nat → Prop) (v : Nat → Rat) (t : Nat)
    (ord : ∀ i j, i<t → j<t → P i → Q j → v i<v j) :
    ∃ x : Rat, ∀ i, i<t → x≠v i ∧ (P i → v i<x) ∧ (Q i → x<v i) := by
  rcases maximal P v t with no|⟨k,kt,pk,high⟩
  · obtain ⟨x,h⟩ := belowAll v t
    exact ⟨x,by intro i it; have := h i it; have := no i it;grind⟩
  · obtain ⟨x,hx,h⟩ := gap v (v k) t
    refine ⟨x,fun i it => ⟨?_,?_,?_⟩⟩
    · by_cases e : v k<v i
      · have := h i it e;grind
      · grind
    · intro pi; have := high i it pi;grind
    · intro qi;exact h i it (ord k i kt it pk qi)

def Agree (W : Nat → Nat → Nat) (n t : Nat) (v : Nat → Rat) :=
  (∀ i j, i<t → j<t → v i=v j → i=j) ∧
  ∀ s i j, s+i<t → s+j<t → i<n → j<n → (v (s+i)<v (s+j) ↔ W s i<W s j)

def Overlap (W : Nat → Nat → Nat) (n : Nat) :=
  ∀ s i j, i+1<n → j+1<n → (W (s+1) i<W (s+1) j ↔ W s (i+1)<W s (j+1))

private theorem slide {W n} (over : Overlap W n) (s d i j : Nat)
    (hi : i+d<n) (hj : j+d<n) :
    W (s+d) i<W (s+d) j ↔ W s (i+d)<W s (j+d) := by
  induction d generalizing i j with
  | zero => simp
  | succ d ih =>
    have e := over (s+d) i j (by omega) (by omega)
    have f := ih (i+1) (j+1) (by omega) (by omega)
    simpa only [show s+(d+1)=s+d+1 by omega,show i+1+d=i+(d+1) by omega,show j+1+d=j+(d+1) by omega] using e.trans f

private theorem extend {W n} (pos : 0<n) (over : Overlap W n)
    (distinct : ∀ s i j, i<n → j<n → W s i=W s j → i=j)
    (t : Nat) (v : Nat → Rat) (h : Agree W n t v) :
    ∃ x : Rat, Agree W n (t+1) (fun i => if i=t then x else v i) := by
  let b := t+1-n
  have bt : b≤t := by dsimp [b];omega
  have tn : t-b<n := by dsimp [b];omega
  let P i := b≤i ∧ W b (i-b)<W b (t-b)
  let Q i := b≤i ∧ W b (t-b)<W b (i-b)
  obtain ⟨x,f⟩ := fresh P Q v t (by
    intro i j it jt pi qj
    obtain ⟨bi,lt⟩ := pi;obtain ⟨bj,gt⟩ := qj
    have e := h.2 b (i-b) (j-b) (by omega) (by omega) (by omega) (by omega)
    rw [show b+(i-b)=i by omega,show b+(j-b)=j by omega] at e
    exact e.mpr (by omega))
  have cmp (s i j : Nat) (ij : s+i<t) (end' : s+j=t) (hn : j<n) :
      (v (s+i)<x ↔ W s i<W s j) ∧ (x<v (s+i) ↔ W s j<W s i) := by
    have bs : b≤s := by dsimp [b];omega
    have e := slide over b (s-b) i j (by omega) (by omega)
    have d := slide over b (s-b) j i (by omega) (by omega)
    rw [show b+(s-b)=s by omega,show i+(s-b)=s+i-b by omega,show j+(s-b)=t-b by omega] at e d
    have ne : W s i≠W s j := fun eq => by have := distinct s i j (by omega) hn eq;omega
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · have p := (f _ ij).2.1 ⟨by omega,e.mp lt⟩
      grind
    · have p := (f _ ij).2.2 ⟨by omega,d.mp gt⟩
      grind
  refine ⟨x,?_,?_⟩
  · intro i j hi hj eq
    by_cases ei : i=t <;> by_cases ej : j=t <;> simp [ei,ej] at eq <;> first
      | omega
      | exact h.1 i j (by omega) (by omega) eq
      | exact False.elim ((f i (by omega)).1 eq.symm)
      | exact False.elim ((f j (by omega)).1 eq)
  · intro s i j hi hj ni nj
    by_cases ei : s+i=t <;> by_cases ej : s+j=t <;> simp only [ei,ej,ite_true,ite_false]
    · have : i=j := by omega
      subst j; simp
    · exact (cmp s j i (by omega) ei ni).2
    · exact (cmp s i j (by omega) ej nj).1
    · exact h.2 s i j (by omega) (by omega) ni nj

/-- Realize compatible strict window orders by a single injective rational sequence. -/
theorem overlap_rational_lift {W n} (pos : 0<n) (over : Overlap W n)
    (distinct : ∀ s i j, i<n → j<n → W s i=W s j → i=j) :
    ∃ a : Nat → Rat, Function.Injective a ∧ ∀ s i j, i<n → j<n →
      (a (s+i)<a (s+j) ↔ W s i<W s j) := by
  classical
  let step (t : Nat) (v : Nat → Rat) := if h : Agree W n t v then (extend pos over distinct t v h).choose else 0
  let history : Nat → Nat → Rat := Nat.rec (fun _ => 0) (fun t prev i => if i=t then step t prev else prev i)
  have agree (t : Nat) : Agree W n t (history t) := by
    induction t with
    | zero => exact ⟨by intros;omega,by intros;omega⟩
    | succ t ih =>
      change Agree W n (t+1) (fun i => if i=t then step t (history t) else history t i)
      simpa only [step,dite_eq_left ih] using (extend pos over distinct t (history t) ih).choose_spec
  let a (i : Nat) := history (i+1) i
  have stable (t i : Nat) (hi : i<t) : history t i=a i := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases eq : i=t
      · subst t;rfl
      · change (if i=t then step t (history t) else history t i)=a i
        simpa [eq] using ih (by omega)
  refine ⟨a,?_,?_⟩
  · intro i j eq
    let t := max i j+1
    have hi : i<t := by dsimp [t];omega
    have hj : j<t := by dsimp [t];omega
    exact (agree t).1 _ _ hi hj (by rwa [stable t i hi,stable t j hj])
  · intro s i j hi hj
    let t := s+n
    have it : s+i<t := by dsimp [t];omega
    have jt : s+j<t := by dsimp [t];omega
    simpa only [stable t _ it,stable t _ jt] using (agree t).2 s i j it jt hi hj

theorem closed_labels_layered {r L} (hr : 0<r) (hL : 1≤L) (W : Nat → Nat → Nat)
    (over : Overlap W (2*r))
    (distinct : ∀ s i j, i<2*r → j<2*r → W s i=W s j → i=j)
    (period : ∀ s i j, i<2*r → j<2*r → (W s i<W s j ↔ W (s+L) i<W (s+L) j)) :
    ∃ D : LayeredDrift L, ∀ s (i j : Fin (2*r)), i<j →
      (W s i.val<W s j.val ↔ D.LayeredLt (s+i.val:Nat) (s+j.val:Nat)) := by
  obtain ⟨a,inj,rep⟩ := overlap_rational_lift (by omega : 0<2*r) over distinct
  obtain ⟨D,ord⟩ := closed_walk_layered_normal_form_rat hL a inj (by
    intro s i j
    exact (rep s _ _ i.isLt j.isLt).trans ((period s _ _ i.isLt j.isLt).trans (rep (s+L) _ _ i.isLt j.isLt).symm))
  refine ⟨D,fun s i j ij => (rep s _ _ i.isLt j.isLt).symm.trans (ord _ _ ?_ ?_)⟩
  all_goals have := j.isLt;change i.val<j.val at ij;omega

/-- Color positions by increasing or decreasing chains. Colors may be unused. -/
def ChainCover {n : Nat} (p q : Nat) (a : Fin n → Int) :=
  ∃ c : Fin n → Sum (Fin p) (Fin q), ∀ i j, i<j → c i=c j →
    match c i with
    | .inl _ => a i<a j
    | .inr _ => a j<a i

private def Cut (v : Nat → Int) (I D : Nat → Prop) (n k : Nat) :=
  k≤n ∧ (∀ i j, i<k → j<k → I i → D j → v i<v j) ∧
  (∀ i j, k≤i → k≤j → i<n → j<n → I i → D j → v j<v i)

private theorem pairCut {n : Nat} {v : Nat → Int} {I D : Nat → Prop}
    (neq : ∀ i j, i<n → j<n → I i → D j → v i≠v j)
    (inc : ∀ i j, i<j → j<n → I i → I j → v i<v j)
    (dec : ∀ i j, i<j → j<n → D i → D j → v j<v i) : ∃ k, Cut v I D n k := by
  let cross k := ∃ i j, i<k ∧ j<k ∧ I i ∧ D j ∧ v j<v i
  have left (k) (kn : k≤n) (no : ¬cross k) (i j) (ik : i<k) (jk : j<k)
      (ii : I i) (dj : D j) : v i<v j := by
    have := neq i j (by omega) (by omega) ii dj
    have bad : ¬v j<v i := fun h => no ⟨i,j,ik,jk,ii,dj,h⟩
    omega
  by_cases h : cross n
  · obtain ⟨m,⟨x,y,xm,ym,ix,dy,e⟩,first⟩ := least_witness cross n h
    have mn : m≤n := by exact Nat.le_of_not_gt (fun gt => first n gt h)
    refine ⟨m-1,by omega,left _ (by omega) (first _ (by omega)),?_⟩
    intro i j ki kj ib jb ii dj
    have lx : v x≤v i := by
      by_cases eq : x=i
      · simp [eq]
      · exact Int.le_of_lt (inc x i (by omega) ib ix ii)
    have uy : v j≤v y := by
      by_cases eq : y=j
      · simp [eq]
      · exact Int.le_of_lt (dec y j (by omega) jb dy dj)
    omega
  · exact ⟨n,by omega,left _ (by omega) h,by intros;omega⟩

private theorem mixedCuts {p q n : Nat} (v : Nat → Int)
    (I : Fin p → Nat → Prop) (D : Fin q → Nat → Prop)
    (neq : ∀ u b i j, i<n → j<n → I u i → D b j → v i≠v j)
    (inc : ∀ u i j, i<j → j<n → I u i → I u j → v i<v j)
    (dec : ∀ b i j, i<j → j<n → D b i → D b j → v j<v i) :
    ∃ k : Fin p → Fin q → Nat, ∀ u b, Cut v (I u) (D b) n (k u b) := by
  classical
  have h u b := pairCut (neq u b) (inc u) (dec b)
  exact ⟨fun u b => Classical.choose (h u b),fun u b => Classical.choose_spec (h u b)⟩

/-- One cut for each pair of opposite chains gives at most `p*q+1` intervals.
Within an interval each pair of opposite chains has a fixed vertical order. -/
theorem mixed_chain_crossing_cuts {p q n : Nat} {a : Fin n → Int}
    (inj : Function.Injective a) (cover : ChainCover p q a) :
    ∃ c : Fin n → Sum (Fin p) (Fin q), ∃ k : Fin p → Fin q → Nat,
      (∀ i j, i<j → c i=c j → match c i with
        | .inl _ => a i<a j | .inr _ => a j<a i) ∧
      ∀ u b, k u b ≤ n ∧ ∀ i j, c i=.inl u → c j=.inr b →
        (i.val<k u b → j.val<k u b → a i<a j) ∧
        (k u b≤i.val → k u b≤j.val → a j<a i) := by
  obtain ⟨c,h⟩ := cover
  let v (i : Nat) := if hi : i<n then a ⟨i,hi⟩ else 0
  let I (u : Fin p) (i : Nat) := ∃ hi : i<n, c ⟨i,hi⟩=.inl u
  let D (b : Fin q) (i : Nat) := ∃ hi : i<n, c ⟨i,hi⟩=.inr b
  obtain ⟨k,hk⟩ := mixedCuts (n:=n) v I D (by
    rintro u b i j hi hj ⟨_,ci⟩ ⟨_,cj⟩ e
    simp only [v,dite_eq_left hi,dite_eq_left hj] at e
    have := congrArg c (inj e)
    simp [ci,cj] at this) (by
    rintro u i j ij _ ⟨hi,ci⟩ ⟨hj,cj⟩
    have step := h ⟨i,hi⟩ ⟨j,hj⟩ ij (ci.trans cj.symm)
    simpa only [v,dite_eq_left hi,dite_eq_left hj,ci] using step) (by
    rintro b i j ij _ ⟨hi,ci⟩ ⟨hj,cj⟩
    have step := h ⟨i,hi⟩ ⟨j,hj⟩ ij (ci.trans cj.symm)
    simpa only [v,dite_eq_left hi,dite_eq_left hj,ci] using step)
  refine ⟨c,k,h,fun u b => ⟨(hk u b).1,?_⟩⟩
  intro i j ci cj
  constructor
  · intro hi hj
    simpa [v] using (hk u b).2.1 i j hi hj ⟨i.isLt,ci⟩ ⟨j.isLt,cj⟩
  · intro hi hj
    simpa [v] using (hk u b).2.2 i j hi hj i.isLt j.isLt ⟨i.isLt,ci⟩ ⟨j.isLt,cj⟩

private theorem residue_chain {L : Nat} (hL : 0<L) (D : LayeredDrift L)
    (t u : Int) (ph : phase hL t = phase hL u) (lt : t<u) :
    if D.sign (phase hL t) then D.LayeredLt t u else D.LayeredLt u t := by
  have remEq : t%(L:Int)=u%(L:Int) := by
    have e := congrArg Fin.val ph
    have := Int.emod_nonneg t (show (L:Int)≠0 by omega)
    have := Int.emod_nonneg u (show (L:Int)≠0 by omega)
    dsimp [phase] at e;omega
  have mulLt : (L:Int)*(t/L)<(L:Int)*(u/L) := by
    have a := Int.emod_add_mul_ediv t (L:Int)
    have b := Int.emod_add_mul_ediv u (L:Int)
    omega
  cases sg : D.sign (phase hL t) <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · refine ⟨hL, .inr ⟨congrArg D.layer ph.symm,.inl ?_⟩⟩
    change height D hL u < height D hL t
    simp [height,←ph,sg,Int.neg_mul];omega
  · refine ⟨hL, .inr ⟨congrArg D.layer ph,.inl ?_⟩⟩
    change height D hL t < height D hL u
    simp [height,←ph,sg];omega
private def monoPhases {L n : Nat} (h : 0<L) (sign : Fin L → Bool) (a : Fin n → Int) : Prop :=
  ∀ i j : Fin n, i<j → phase h i.val=phase h j.val →
    if sign (phase h i.val) then a i<a j else a j<a i

private theorem cycle_avoiders {r L} (hr : 0<r) (hL : 1≤L) (W : Nat → Nat → Nat)
    (over : Overlap W (2*r))
    (distinct : ∀ s i j, i<2*r → j<2*r → W s i=W s j → i=j)
    (period : ∀ s i j, i<2*r → j<2*r → (W s i<W s j ↔ W (s+L) i<W (s+L) j))
    (bad : ∀ s, ¬ IsGoodWindow (fun i : Fin (2*r) => (W s i.val:Int))) :
    ∃ sign : Fin L → Bool, ∀ N, ∃ a : Fin N → Int,
       monoPhases hL sign a ∧ IsAvoidingSeq r a := by
  obtain ⟨D,rep⟩ := closed_labels_layered hr hL W over distinct period
  refine ⟨D.sign,fun N => ?_⟩
  obtain ⟨a,inj,realize⟩ := layered_drift_realizes_slice hL D 0 N
  have real (i j : Fin N) : a i<a j ↔ D.LayeredLt i.val j.val := by simpa using realize i j
  refine ⟨a,?_,inj,?_⟩
  · intro i j ij eq
    have lower : (i.val:Int)<j.val := by exact_mod_cast ij
    have hc := residue_chain hL D i.val j.val eq lower
    cases sg : D.sign (phase hL i.val) <;> simp only [sg,ite_true,ite_false,Bool.false_eq_true] at hc ⊢
    · exact (real j i).mpr hc
    · exact (real i j).mpr hc
  · intro s hs good
    have coincide (i j : Fin (2*r)) (lt : i<j) :
        window a r s hs i < window a r s hs j ↔ W s i.val<W s j.val := by
      let x : Fin N := ⟨s+i.val,by have := i.isLt;omega⟩
      let y : Fin N := ⟨s+j.val,by have := j.isLt;omega⟩
      exact (real x y).trans (rep s i j lt).symm
    apply bad s
    rw [good_iff_pairInvolution] at good ⊢
    rcases good with ⟨g,hg⟩|⟨g,hg⟩
    · left;refine ⟨g,fun i => ⟨(hg i).1,(hg i).2.1,fun lt => ?_⟩⟩
      change (W s i.val:Int)<(W s (g i).val:Int)
      exact_mod_cast (coincide i (g i) lt).mp ((hg i).2.2 lt)
    · right;refine ⟨g,fun i => ⟨(hg i).1,(hg i).2.1,fun lt => ?_⟩⟩
      have neq : W s i.val≠W s (g i).val := by
        intro eq;exact (hg i).2.1 (Fin.ext (distinct s _ _ i.isLt (g i).isLt eq).symm)
      have neg : ¬ W s i.val<W s (g i).val := fun q => by
        have := (coincide i (g i) lt).mpr q
        have := (hg i).2.2 lt
        omega
      have h : W s (g i).val<W s i.val := by omega
      change (W s (g i).val:Int)<(W s i.val:Int)
      exact_mod_cast h

private def num (b : Nat → Bool) (e : Bool) : Nat → Nat
  | 0 => 0
  | i+1 => num b e i + if b i=e then 1 else 0

private theorem num_mono (b : Nat → Bool) (e : Bool) {i j : Nat} (h : i≤j) :
    num b e i≤num b e j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases eq : i=j+1
    · simp [eq]
    · have := ih (by omega);simp only [num];split <;> omega

private theorem num_lt (b : Nat → Bool) (e : Bool) {i j : Nat} (h : i<j) (be : b i=e) :
    num b e i<num b e j := by
  have z := num_mono b e (i:=i+1) (j:=j) (by omega)
  simp [num,be] at z;omega

private theorem phase_cover {L : Nat} (hL : 0<L) (sign : Fin L → Bool) :
    ∃ p q, p+q=L ∧ ∀ N (a : Fin N → Int), monoPhases hL sign a → ChainCover p q a := by
  let b (i : Nat) := if h : i<L then sign ⟨i,h⟩ else false
  have bs (f : Fin L) : b f.val=sign f := by simp [b,f.isLt]
  have total (i : Nat) : num b true i+num b false i=i := by
    induction i with
    | zero => rfl
    | succ i ih => cases eq : b i <;> simp [num,eq] <;> omega
  refine ⟨num b true L,num b false L,total L,?_⟩
  intro n a mono
  let tag (f : Fin L) : Sum (Fin (num b true L)) (Fin (num b false L)) :=
    if h : b f.val=true then .inl ⟨num b true f.val,num_lt b true f.isLt h⟩
    else .inr ⟨num b false f.val,num_lt b false f.isLt (by simpa using h)⟩
  have same (x y : Fin L) (e : Bool) (hx : b x.val=e) (hy : b y.val=e)
      (eq : num b e x.val=num b e y.val) : x=y := by
    apply Fin.ext
    by_cases h : x.val<y.val
    · have := num_lt b e h hx;omega
    · by_cases z : y.val<x.val
      · have := num_lt b e z hy;omega
      · omega
  let f (i : Fin n) := phase hL i.val
  refine ⟨fun i => tag (f i),?_⟩
  intro i j ij eq
  change tag (f i)=tag (f j) at eq
  have rule (p : f i=f j) := mono i j ij p

  cases x : b (f i).val <;> cases y : b (f j).val <;> simp [tag,x,y,Fin.ext_iff] at eq ⊢
  · have same' := same _ _ false x y eq
    have h := rule same'
    change (if sign (f i) then _ else _) at h
    simpa [←bs (f i),x] using h
  · have same' := same _ _ true x y eq
    have h := rule same'
    change (if sign (f i) then _ else _) at h
    simpa [←bs (f i),x] using h

def FiniteRung (r p q : Nat) := ∃ N, ∀ a : Fin N → Int, ChainCover p q a → ¬IsAvoidingSeq r a
def FiniteThreshold (r : Nat) := ∃ N, ∀ a : Fin N → Int, ¬IsAvoidingSeq r a

private theorem cycle_breaks_rung {r L} (hr : 0<r) (hL : 1≤L) (W : Nat → Nat → Nat)
    (over : Overlap W (2*r))
    (distinct : ∀ s i j, i<2*r → j<2*r → W s i=W s j → i=j)
    (period : ∀ s i j, i<2*r → j<2*r → (W s i<W s j ↔ W (s+L) i<W (s+L) j))
    (bad : ∀ s, ¬ IsGoodWindow (fun i : Fin (2*r) => (W s i.val:Int))) :
    ∃ p q, p+q=L ∧ ¬FiniteRung r p q := by
  obtain ⟨sg,all'⟩ := cycle_avoiders hr hL W over distinct period bad
  obtain ⟨p,q,size,cover⟩ := phase_cover hL sg
  refine ⟨p,q,size,?_⟩
  rintro ⟨N,hN⟩
  obtain ⟨a,phase',av⟩ := all' N
  exact hN a (cover N a phase') av

private def words (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => alphabet.flatMap (fun x => (words alphabet n).map (x :: ·))

private theorem ofFn_word {alphabet : List α} {n : Nat} (f : Fin n → α)
    (hf : ∀ i, f i ∈ alphabet) : List.ofFn f ∈ words alphabet n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [List.ofFn_succ,words,List.mem_flatMap]
    exact ⟨f 0,hf 0,List.mem_map.mpr ⟨_,ih (f ∘ Fin.succ) (by intro i; exact hf _),rfl⟩⟩

private theorem collision [DecidableEq α] (states : List α) (f : Nat → α)
    (inList : ∀ i, i≤states.length → f i∈states) :
    ∃ i j, i<j ∧ j≤states.length ∧ f i=f j := by
  apply Classical.byContradiction
  intro no
  let xs := List.range (states.length+1)
  have inj (i : Nat) (hi : i∈xs) (j : Nat) (hj : j∈xs) (e : f i=f j) : i=j := by
    simp only [xs,List.mem_range] at hi hj
    by_cases h : i<j
    · exact False.elim (no ⟨i,j,h,by omega,e⟩)
    · by_cases g : j<i
      · exact False.elim (no ⟨j,i,g,by omega,e.symm⟩)
      · omega
  have nd : (xs.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact (List.nodup_range (n:=states.length+1)).imp_of_mem (by
      intro i j hi hj ne eq; exact ne (inj i hi j hj eq))
  have sub : xs.map f ⊆ states := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact inList _ (by simpa [xs,Nat.lt_succ_iff] using hi)
  have bd := nd.length_le_of_subset sub
  simp [xs] at bd
  omega

private theorem lowerOn (v : Nat → Int) (n : Nat) : ∃ m, ∀ i, i<n → m≤v i := by
  induction n with
  | zero => exact ⟨0,by omega⟩
  | succ n ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨min m (v n),fun i hi => ?_⟩
    by_cases lt : i<n
    · have := h i lt; omega
    · have : i=n := by omega
      subst i; omega

theorem extract_avoiding_cycle {r : Nat} (hr : 0<r)
    (unb : ∀ n, ∃ a : Fin n → Int, IsAvoidingSeq r a) :
    ∃ L, 1≤L ∧ ∃ W : Nat → Nat → Nat, Overlap W (2*r) ∧
      (∀ s i j, i<2*r → j<2*r → W s i=W s j → i=j) ∧
      (∀ s i j, i<2*r → j<2*r → (W s i<W s j ↔ W (s+L) i<W (s+L) j)) ∧
      (∀ s, ¬ IsGoodWindow (fun i : Fin (2*r) => (W s i.val:Int))) := by
  let m := 2*r-1
  let rows := words [false,true] m
  let states := words rows m
  let N := states.length+2*r
  obtain ⟨a,av⟩ := unb N
  let v i := if h : i<N then a ⟨i,h⟩ else 0
  obtain ⟨base,lb⟩ := lowerOn v N
  let natV i := (v i-base).toNat
  have cert (i : Nat) (hi : i<N) : (natV i:Int)=v i-base := by
    dsimp [natV]; have := lb i hi; omega
  let row s (i : Fin m) := List.ofFn (fun j : Fin m => decide (natV (s+i.val)<natV (s+j.val)))
  let state s := List.ofFn (row s)
  have fs s : state s∈states := ofFn_word _ (fun i => ofFn_word _ (by intro j; cases decide (natV (s+i.val)<natV (s+j.val)) <;> simp))
  obtain ⟨u,w,uw,wn,eq⟩ := collision states state (fun i _ => fs i)
  have seam (i j : Nat) (hi : i<m) (hj : j<m) :
      natV (u+i)<natV (u+j) ↔ natV (w+i)<natV (w+j) := by
    have roweq := congrArg (fun z : List (List Bool) => z[i]!) eq
    have bit := congrArg (fun z : List Bool => z[j]!) roweq
    simpa [state,row,hi,hj] using bit
  let L := w-u
  have pos : 0<L := by dsimp [L]; omega
  let start t := u+t%L
  let W s i := natV (start s+i)
  have within t : start t<w := by
    have := Nat.mod_lt t pos; dsimp [start,L] at *; omega
  have bounds (t i : Nat) (hi : i<2*r) : start t+i<N := by
    have := within t; dsimp [N]; omega
  refine ⟨L,by omega,W,?_,?_,?_,?_⟩
  · intro t i j hi hj
    have md := Nat.mod_lt t pos
    by_cases turn : t%L+1=L
    · have next : (t+1)%L=0 := by rw [←Nat.mod_add_mod,turn,Nat.mod_self]
      have en : start t+1=w := by dsimp [start,L] at *; omega
      have us : start (t+1)=u := by simp [start,next]
      change natV (start (t+1)+i)<natV (start (t+1)+j) ↔
        natV (start t+(i+1))<natV (start t+(j+1))
      rw [us,show start t+(i+1)=w+i by omega,show start t+(j+1)=w+j by omega]
      exact seam i j (by dsimp [m]; omega) (by dsimp [m]; omega)
    · have lt : t%L+1<L := by omega
      have next : (t+1)%L=t%L+1 := by rw [←Nat.mod_add_mod, Nat.mod_eq_of_lt lt]
      have st : start (t+1)=start t+1 := by simp [start,next,Nat.add_assoc]
      simp [W,st,Nat.add_assoc,Nat.add_comm 1]
  · intro t i j hi hj eq
    have eqv := congrArg (fun k : Nat => (k:Int)) eq
    change (natV (start t+i):Int)=(natV (start t+j):Int) at eqv
    rw [cert _ (bounds t i hi),cert _ (bounds t j hj)] at eqv
    have ax : a ⟨start t+i,bounds t i hi⟩=a ⟨start t+j,bounds t j hj⟩ := by
      simpa [v,bounds t i hi,bounds t j hj] using (show v (start t+i)=v (start t+j) by omega)
    have := congrArg Fin.val (av.1 ax)
    dsimp at this; omega
  · intro t i j _ _
    simp [W,start]
  · intro t good
    have win : start t+2*r≤N := by have := within t; dsimp [N]; omega
    apply av.2 (start t) win
    have ev (i : Fin (2*r)) : (W t i.val:Int)=window a r (start t) win i-base := by
      simpa [W,v,window,bounds t i.val i.isLt] using cert _ (bounds t i.val i.isLt)
    rw [good_iff_pairInvolution] at good ⊢
    rcases good with ⟨f,h⟩|⟨f,h⟩
    · left; exact ⟨f,fun i => ⟨(h i).1,(h i).2.1,fun lt => by
        have e := (h i).2.2 lt; change (W t i.val:Int)<(W t (f i).val:Int) at e
        rw [ev,ev] at e; omega⟩⟩
    · right; exact ⟨f,fun i => ⟨(h i).1,(h i).2.1,fun lt => by
        have e := (h i).2.2 lt; change (W t (f i).val:Int)<(W t i.val:Int) at e
        rw [ev,ev] at e; omega⟩⟩

/-- For fixed window size, each chain-cover class may have its own finite threshold. -/
theorem chain_ladder_finiteness_iff {r : Nat} (hr : 0<r) :
    FiniteThreshold r ↔ ∀ p q, FiniteRung r p q := by
  constructor
  · rintro ⟨N,h⟩ p q;exact ⟨N,fun a _ => h a⟩
  · intro rungs
    apply Classical.byContradiction
    intro no
    have unb (n : Nat) : ∃ a : Fin n → Int, IsAvoidingSeq r a := by
      apply Classical.byContradiction;intro empty
      exact no ⟨n,fun a av => empty ⟨a,av⟩⟩
    obtain ⟨L,pos,W,over,dis,period,bad⟩ := extract_avoiding_cycle hr unb
    obtain ⟨p,q,_,counter⟩ := cycle_breaks_rung hr pos W over dis period bad
    exact counter (rungs p q)

def windowOf (letters : Array Nat) (i : Fin 4) : Int :=
  let x := letters[i.val]!
  (8:Int)*x + if x=1 then -(i.val:Int) else i.val

def w1 := windowOf #[0,2,1,0]
def w2 := windowOf #[0,2,1,1]
def w3 := windowOf #[2,1,0,2]

theorem middle_band_avoiding_windows : ¬ IsGoodWindow (r:=2) w1 ∧ ¬ IsGoodWindow (r:=2) w2 ∧
    ¬ IsGoodWindow (r:=2) w3 := by
  have h : goodTest (r:=2) w1=false ∧ goodTest (r:=2) w2=false ∧ goodTest (r:=2) w3=false := by decide +kernel
  simp only [←goodTest_iff,h.1,h.2.1,h.2.2,Bool.false_eq_true,not_false_eq_true,and_self]

def Interior (a b c d : Int) :=
  (a<0 ∨ b<0 ∨ c<0 ∨ d<0) ∧ (0<a ∨ 0<b ∨ 0<c ∨ 0<d)

def AllInterior (l m h : Int) :=
  Interior l (m+l) (h+m+l) (l+h+m+l) ∧
  Interior m (m+m) (h+m+m) (l+h+m+m) ∧
  Interior h (l+h) (m+l+h) (h+m+l+h)

private theorem nonnegative_sum {l m h : Int} (total : 0≤l+m+h)
    (all' : AllInterior l m h) : False := by
  obtain ⟨⟨a,_⟩,⟨b,_⟩,⟨c,_⟩⟩ := all'
  have mm : m<0 := by omega
  have hh : h<0 := by omega
  omega

theorem middle_band_no_scalar_weights (l m h : Int) : ¬ AllInterior l m h := by
  intro all'
  by_cases u : 0≤l+m+h
  · exact nonnegative_sum u all'
  · apply nonnegative_sum (l := -l) (m := -m) (h := -h) (by omega)
    dsimp [AllInterior,Interior] at all' ⊢
    omega


/-- An inversion strictly increases the canonical colour. -/
private theorem canonical {n : Nat} (v : Fin n → Int) (inj : Function.Injective v)
    (k : Fin n → Fin 3) (hc : ∀ i j, i<j → k i=k j → v i<v j) :
    ∃ c : Fin n → Nat, (∀ i, c i < 3) ∧
      ∀ i j, i<j → c j ≤ c i → v i < v j := by
  classical
  let T (i : Fin n) := ∃ j, j<i ∧ v i<v j
  let U (i : Fin n) := ∃ j, j<i ∧ v i<v j ∧ T j
  let c (i : Fin n) := if U i then 2 else if T i then 1 else 0
  refine ⟨c,fun i => by simp [c]; split <;> (try split) <;> omega,?_⟩
  intro i j ij less
  by_cases e : v i < v j
  · exact e
  have neq : v i ≠ v j := fun h => Fin.ne_of_lt ij (inj h)
  have inv : v j<v i := by omega
  have tj : T j := ⟨i,ij,inv⟩
  by_cases ti : T i
  · have uj : U j := ⟨i,ij,inv,ti⟩
    have ui : U i := by apply Classical.byContradiction; intro h; simp [c,uj,h,ti] at less
    obtain ⟨x,xi,vx,y,yx,vy⟩ := ui
    have ne (p q : Fin n) (h : p<q) (w : v q < v p) : (k p).val ≠ (k q).val := by
      intro e; have := hc p q h (Fin.ext e); omega
    have a := ne y x yx vy
    have b := ne y i (Fin.lt_trans yx xi) (by omega)
    have d := ne y j (Fin.lt_trans yx (Fin.lt_trans xi ij)) (by omega)
    have f := ne x i xi vx
    have g := ne x j (Fin.lt_trans xi ij) (by omega)
    have s := ne i j ij inv
    have := (k y).isLt
    have := (k x).isLt
    have := (k i).isLt
    have := (k j).isLt
    omega
  · have ui : ¬ U i := fun ⟨x,h,z,_⟩ => ti ⟨x,h,z⟩
    simp [c,ui,ti,tj] at less
    split at less <;> omega

private def occ (c : Nat → Nat) (xs : List Nat) (d : Nat) := xs.countP (fun x => c x == d)

private theorem removedCount (c : Nat → Nat) (xs : List Nat) (i : Nat) (hi : i<xs.length) (d : Nat) :
    occ c (xs.eraseIdx i) d + (if c xs[i]=d then 1 else 0) = occ c xs d := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [occ,List.countP_cons]
    | succ i =>
      have h := ih i (by simpa using hi)
      simp only [List.eraseIdx_cons_succ,List.getElem_cons_succ,occ,List.countP_cons] at *
      omega

private theorem evenCover (v : Nat → Int) (c : Nat → Nat) (xs : List Nat)
    (chain : xs.Pairwise (fun x y => c x=c y → v y < v x))
    (even : ∀ d, occ c xs d % 2 = 0) : Cover (· < ·) (xs.map v) := by
  cases xs with
  | nil => exact .nil
  | cons x xs =>
    have e := even (c x)
    simp only [occ,List.countP_cons,beq_self_eq_true,ite_true] at e
    obtain ⟨y,hy,eq⟩ := List.countP_pos_iff.mp (by omega :
      0<xs.countP (fun y => c y == c x))
    have same : c y=c x := by simpa using eq
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
    apply Cover.pair (⟨i,by simpa⟩ : Fin (xs.map v).length)
    · simpa using (List.pairwise_cons.mp chain).1 _ (List.getElem_mem hi) same.symm
    · have eqm : (xs.map v).eraseIdx i = (xs.eraseIdx i).map v := by
        apply List.ext_getElem
        · simp [List.length_eraseIdx]
        · intro j h₁ h₂; simp [List.getElem_eraseIdx]; split <;> simp_all
      rw [eqm]
      apply evenCover v c _ ((List.pairwise_cons.mp chain).2.sublist (List.eraseIdx_sublist ..))
      intro d
      have h := removedCount c xs i hi d
      have a := even d
      simp only [occ,List.countP_cons, beq_iff_eq] at *
      rw [same] at h
      split at h <;> simp_all <;> omega
termination_by xs.length
decreasing_by subst_vars; simp [List.length_eraseIdx,hi]; omega

/-- Extract two points as a fourth colour. Their old classes each lose one. -/
private theorem recolourCount (xs : List Nat) (c : Nat → Nat) (x y special : Nat)
    (hx : x ∈ xs) (hy : y ∈ xs)
    (xy : x ≠ y) (nd : xs.Nodup) (d : Nat) :
    let f i := if i=x ∨ i=y then special else c i
    occ f xs d + (if c x=d then 1 else 0) + (if c y=d then 1 else 0) =
      occ c xs d + (if special=d then 2 else 0) := by
  let f i := if i=x ∨ i=y then special else c i
  have gen (ys : List Nat) (dn : ys.Nodup) :
      occ f ys d + (if x ∈ ys ∧ c x=d then 1 else 0) + (if y ∈ ys ∧ c y=d then 1 else 0) =
      occ c ys d + (if x ∈ ys ∧ special=d then 1 else 0) + (if y ∈ ys ∧ special=d then 1 else 0) := by
    induction ys with
    | nil => simp [occ]
    | cons z ys ih =>
      have h := ih (List.nodup_cons.mp dn).2
      have nz := (List.nodup_cons.mp dn).1
      simp only [occ,List.countP_cons,List.mem_cons,beq_iff_eq] at *
      dsimp only [f] at *
      by_cases zx : z=x
      · subst z
        simp only [nz,xy,Ne.symm xy,or_false,false_or,true_and,false_and,
          ite_true,ite_false,eq_self] at h ⊢
        grind
      by_cases zy : z=y
      · subst z
        simp only [nz,xy,Ne.symm xy,or_false,or_true,false_or,true_and,false_and,
          ite_true,ite_false,eq_self] at h ⊢
        grind
      simp only [zx,zy,Ne.symm zx,Ne.symm zy,false_or,ite_false] at *
      omega
  have h := gen xs nd
  by_cases e : special=d <;> simpa [hx,hy,e,f,Nat.add_assoc] using h

private theorem pairCover (xs : List Nat) (v : Nat → Int) (c : Nat → Nat)
    (ord : xs.Pairwise (· > ·)) (chain : ∀ i ∈ xs, ∀ j ∈ xs, i<j → c i=c j → v i<v j)
    (bound : ∀ i ∈ xs, c i<3) (x y : Nat) (hx : x ∈ xs) (hy : y ∈ xs)
    (xy : x<y) (edge : v x<v y) (dc : c x ≠ c y)
    (odd : ∀ d, occ c xs d % 2 = if d=c x ∨ d=c y then 1 else 0) :
    Cover (· < ·) (xs.map v) := by
  let f i := if i=x ∨ i=y then 3 else c i
  apply evenCover v f
  · apply List.pairwise_iff_getElem.mpr
    intro a b ha hb ab
    have lt := List.pairwise_iff_getElem.mp ord a b ha hb ab
    have memA := List.getElem_mem ha
    have memB := List.getElem_mem hb
    have ba := bound _ memA
    have bb := bound _ memB
    have ch := chain _ memB _ memA lt
    dsimp [f]; split <;> split <;> grind
  · intro d
    have h := recolourCount xs c x y 3
      hx hy (by omega) (ord.imp (by intro a b h; omega)) d
    change occ f xs d + _ + _ = _ at h
    have o := odd d
    have bx := bound x hx
    have byy := bound y hy
    split at o <;> split at h <;> split at h <;> split at h <;> omega

private abbrev State := Bool × Bool × Bool
private def parity (c : Nat → Nat) (xs : List Nat) : State :=
  (decide (occ c xs 0 % 2=1), decide (occ c xs 1 % 2=1), decide (occ c xs 2 % 2=1))
private def bit (p : State) (k : Nat) := if k=0 then p.1 else if k=1 then p.2.1 else p.2.2
private def two (q : State) : Prop := q=(true,true,false) ∨ q=(true,false,true) ∨ q=(false,true,true)
private def toggle (q : State) (i : Nat) : State :=
  if i=0 then (!q.1,q.2) else if i=1 then (q.1,!q.2.1,q.2.2) else (q.1,q.2.1,!q.2.2)

private theorem parityCons (c : Nat → Nat) (xs : List Nat) (i : Nat) (h : c i<3) :
    parity c (i::xs)=toggle (parity c xs) (c i) := by
  have opts : c i=0 ∨ c i=1 ∨ c i=2 := by omega
  have flip (z : Nat) : decide ((z+1)%2=1) = !decide (z%2=1) := by
    by_cases h : z%2=1
    · have hh : (z+1)%2≠1 := by omega
      simp [h,hh]
    · have hh : (z+1)%2=1 := by omega
      simp [h,hh]
  rcases opts with e|e|e <;> simp [flip,parity,toggle,occ,e] <;> grind

private theorem parityRev (c : Nat → Nat) (xs : List Nat) : parity c xs.reverse = parity c xs := by
  simp [parity,occ] <;> grind

private theorem total (c : Nat → Nat) (xs : List Nat) (h : ∀ i ∈ xs, c i<3) :
    occ c xs 0 + occ c xs 1 + occ c xs 2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have b := h x (by simp)
    have opts : c x=0 ∨ c x=1 ∨ c x=2 := by omega
    have hh := ih (fun i hi => h i (by simp [hi]))
    rcases opts with e|e|e <;> simp [occ,e] at * <;> omega

private theorem bitOdd (c : Nat → Nat) (xs : List Nat) (d : Nat) (hd : d<3) :
    bit (parity c xs) d = true ↔ occ c xs d%2=1 := by
  have opts : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases opts with e|e|e <;> simp [e,bit,parity]

private theorem badColour (v : Nat → Int) (c : Nat → Nat) (xs : List Nat)
    (ord : xs.Pairwise (· > ·)) (bound : ∀ i ∈ xs, c i<3)
    (canon : ∀ i ∈ xs, ∀ j ∈ xs, i<j → c j≤c i → v i<v j)
    (bad : ¬ Cover (· < ·) (xs.map v)) (len : xs.length%2=0) :
    two (parity c xs) ∧ ∀ i ∈ xs, ∀ j ∈ xs, i<j → c i≠c j →
      bit (parity c xs) (c i)=true → bit (parity c xs) (c j)=true → c i<c j := by
  have high (d : Nat) (hd : 3≤d) : occ c xs d=0 :=
    List.countP_eq_zero.mpr (fun i hi => by have := bound i hi; simp; omega)
  have odds := total c xs bound
  have nonzero : ∃ d, occ c xs d%2≠0 := by
    apply Classical.byContradiction; intro no
    apply bad
    apply evenCover v c
    · apply List.pairwise_iff_getElem.mpr; intro i j hi hj ij e
      exact canon _ (List.getElem_mem hj) _ (List.getElem_mem hi)
        (List.pairwise_iff_getElem.mp ord i j hi hj ij) (by omega)
    · intro d; exact Classical.byContradiction (fun e => no ⟨d,e⟩)
  obtain ⟨d,hd⟩ := nonzero
  have lt : d<3 := by
    apply Classical.byContradiction; intro no; rw [high d (by omega)] at hd; contradiction
  have opts : d=0 ∨ d=1 ∨ d=2 := by omega
  have tw : two (parity c xs) := by
    simp [two,parity]
    rcases opts with e|e|e <;> subst d <;> omega
  refine ⟨tw,?_⟩
  intro i hi j hj ij dc a b
  apply Classical.byContradiction; intro le
  apply bad
  apply pairCover xs v c ord (fun x hx y hy xy eq => canon x hx y hy xy (by omega))
    bound i j hi hj ij (canon i hi j hj ij (by omega)) dc
  intro k
  have ha := (bitOdd c xs _ (bound i hi)).mp a
  have hb := (bitOdd c xs _ (bound j hj)).mp b
  have ci := bound i hi
  have cj := bound j hj
  by_cases e : k=c i ∨ k=c j
  · rcases e with e|e <;> simp [e,ha,hb]
  · simp [e]
    by_cases hk : 3≤k
    · simp [high k hk]
    · have states (z : Nat) (h : z<3) : z=0 ∨ z=1 ∨ z=2 := by omega
      rcases states (c i) ci with e1|e1|e1 <;> rcases states (c j) cj with e2|e2|e2 <;>
        rcases states k (by omega) with e3|e3|e3 <;> simp_all <;> omega
private def leftOK (q : State) (l : Fin 3) : Prop :=
  two (toggle q l) ∧ ∀ k : Fin 3, bit q k=true → bit (toggle q l) l=true →
    bit (toggle q l) k=true → l≠k → l<k
private def rightOK (q : State) (r : Fin 3) : Prop :=
  two (toggle q r) ∧ ∀ k : Fin 3, bit q k=true → bit (toggle q r) r=true →
    bit (toggle q r) k=true → r≠k → k<r

instance (q : State) : Decidable (two q) := by unfold two; infer_instance
instance (q : State) (x : Fin 3) : Decidable (leftOK q x) := by unfold leftOK; infer_instance
instance (q : State) (x : Fin 3) : Decidable (rightOK q x) := by unfold rightOK; infer_instance
private theorem table : ∀ a b c d e f : Bool, ∀ l x y r : Fin 3,
    let q : State := (a,b,c)
    let p : State := (d,e,f)
    leftOK q l → rightOK q y → leftOK p x → rightOK p r →
    toggle q y=toggle p x →
    (x=0 ∧ y=2) ∨ (x=y ∧ q=(true,true,true)) := by
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> dsimp only <;> decide +kernel

private def ids (s n : Nat) := List.range' s n
private def Q (c : Nat → Nat) (s n : Nat) := parity c (ids s n)

private theorem qRight (c : Nat → Nat) (s n : Nat) (h : c (s+n)<3) :
    Q c s (n+1) = toggle (Q c s n) (c (s+n)) := by
  unfold Q ids
  rw [List.range'_1_concat,← parityRev, List.reverse_append]
  simp only [List.reverse_singleton,List.singleton_append,parityCons _ _ _ h,parityRev]

private theorem qLeft (c : Nat → Nat) (s n : Nat) (h : c s<3) :
    Q c s (n+1) = toggle (Q c (s+1) n) (c s) := parityCons _ _ _ h

private theorem existsColour {c : Nat → Nat} {s n k : Nat} (hk : k<3) (h : bit (Q c s n) k=true) :
    ∃ i, s≤i ∧ i<s+n ∧ c i=k := by
  have e := (bitOdd c (ids s n) k hk).mp h
  obtain ⟨i,hi,ci⟩ := List.countP_pos_iff.mp (by change 0<occ c (ids s n) k; omega :
    0<(ids s n).countP (fun i => c i == k))
  exact ⟨i,(List.mem_range'_1.mp hi).1,(List.mem_range'_1.mp hi).2,by simpa using ci⟩

private def GoodMask (c : Nat → Nat) (s n : Nat) : Prop :=
  two (Q c s n) ∧ ∀ i j, s≤i → i<j → j<s+n → c i≠c j →
      bit (Q c s n) (c i)=true → bit (Q c s n) (c j)=true → c i<c j

private theorem endpoints {c : Nat → Nat} {s m : Nat} (bound : ∀ i, c i<3)
    (hL : GoodMask c s (m+1)) (hR : GoodMask c (s+1) (m+1)) :
    leftOK (Q c (s+1) m) ⟨c s,bound _⟩ ∧
    rightOK (Q c (s+1) m) ⟨c (s+1+m),bound _⟩ := by
  constructor
  · unfold leftOK
    simp only [← qLeft c s m (bound _)]
    refine ⟨hL.1,?_⟩
    intro k h hl hk ne
    obtain ⟨i,hi,hm,ci⟩ := existsColour k.isLt h
    change c s<k.val
    rw [← ci]
    exact hL.2 s i (by omega) (by omega) (by omega)
      (fun eq => ne (Fin.ext (eq.trans ci))) hl (by simpa [ci] using hk)
  · unfold rightOK
    simp only [← qRight c (s+1) m (bound _)]
    refine ⟨hR.1,?_⟩
    intro k h hr hk ne
    obtain ⟨i,hi,hm,ci⟩ := existsColour k.isLt h
    change k.val<c (s+1+m)
    rw [← ci]
    exact hR.2 i (s+1+m) hi hm (by omega)
      (fun eq => ne (Fin.ext (eq.symm.trans ci))) (by simpa [ci] using hk) hr

private theorem hasOne : ∀ a b c : Bool, ∀ l r : Fin 3,
    leftOK (a,b,c) l → rightOK (a,b,c) r → b=true := by
  intro a b c
  cases a <;> cases b <;> cases c <;> decide +kernel

private theorem maskLinear {m : Nat} (hm : 0<m) (c : Nat → Nat) (bound : ∀ i, c i<3)
    (bad : ∀ s, s≤m+3 → GoodMask c s (m+1)) : False := by
  let v i : Fin 3 := ⟨c i,bound _⟩
  have step s (lo : 1≤s) (hi : s≤m+2) :
      (c s=0 ∧ c (s+m)=2) ∨ (c s=c (s+m) ∧ Q c s m=(true,true,true)) := by
    obtain ⟨i,rfl⟩ : ∃ i, s=i+1 := ⟨s-1,by omega⟩
    have a := endpoints bound (bad i (by omega)) (bad (i+1) (by omega))
    have b := endpoints bound (bad (i+1) (by omega)) (bad (i+1+1) (by omega))
    let q := Q c (i+1) m
    let p := Q c (i+1+1) m
    have eq : toggle q (v (i+1+m)) = toggle p (v (i+1)) :=
      (qRight c (i+1) m (bound _)).symm.trans (qLeft c (i+1) m (bound _))
    have h := table q.1 q.2.1 q.2.2 p.1 p.2.1 p.2.2
      (v i) (v (i+1)) (v (i+1+m)) (v (i+1+1+m)) a.1 a.2 b.1 b.2 eq
    rcases h with ⟨x,y⟩|⟨x,y⟩
    · exact .inl ⟨congrArg Fin.val x,congrArg Fin.val y⟩
    · exact .inr ⟨congrArg Fin.val x,y⟩
  have get2 : ∃ i, 2≤i ∧ i<2+m ∧ c i=2 := by
    rcases step 1 (by omega) (by omega) with ⟨_,endc⟩|⟨same,tr⟩
    · exact ⟨1+m,by omega,by omega,endc⟩
    · obtain ⟨i,hi,ub,ci⟩ := existsColour (k:=2) (by decide) (by rw [tr]; rfl)
      by_cases e : i=1
      · subst i; exact ⟨1+m,by omega,by omega,by omega⟩
      · exact ⟨i,by omega,by omega,ci⟩
  have get0 : ∃ i, 2+m≤i ∧ i<2+m+m ∧ c i=0 := by
    rcases step (2+m) (by omega) (by omega) with ⟨startc,_⟩|⟨_,tr⟩
    · exact ⟨2+m,by omega,by omega,startc⟩
    · exact existsColour (k:=0) (by decide) (by rw [tr]; rfl)
  have get1 : ∃ i, 2≤i ∧ i<2+m ∧ c i=1 := by
    have ⟨l,r⟩ := endpoints bound (bad 1 (by omega)) (bad 2 (by omega))
    let q := Q c 2 m
    have h := hasOne q.1 q.2.1 q.2.2 _ _ l r
    exact existsColour (k:=1) (by decide) h
  let fixed (x : Nat) := 2≤x ∧ x<2+m ∧ c (x+m)=c x
  obtain ⟨u,ul,uu,cu⟩ := get0
  obtain ⟨v,vl,vu,cv⟩ := get1
  obtain ⟨w,wl,wu,cw⟩ := get2
  let x := u-m
  have xl : 2≤x := by dsimp [x]; omega
  have xu : x<2+m := by dsimp [x]; omega
  have ex : x+m=u := by dsimp [x]; omega
  have sx := step x (by omega) (by omega)
  have sv := step v (by omega) (by omega)
  have sw := step w (by omega) (by omega)
  rw [ex] at sx
  have cx : c x=0 := by rcases sx with h|h <;> omega
  have fx : fixed x := ⟨xl,xu,by rw [ex]; omega⟩
  have fv : fixed v := ⟨vl,vu,by rcases sv with h|h <;> omega⟩
  have fw : fixed w := ⟨wl,wu,by rcases sw with h|h <;> omega⟩
  have no (i j k : Nat) (fi : fixed i) (fj : fixed j) (fk : fixed k)
      (ij : i<j) (jk : j<k) (a : c i≠c j) (b : c j≠c k) (d : c k≠c i) : False := by
    have sorted (i j k : Nat) (f : fixed i) (ij : i<j) (jk : j<k) (ku : k<i+m)
        (a : c j≠c i) (b : c k≠c i) (d : c j≠c k) : c j<c k := by
      obtain ⟨lo,up,eq⟩ := f
      rcases step i (by omega) (by omega) with h|⟨_,tr⟩
      · omega
      have other (n : Nat) (bn : n<3) (ne : n≠c i) : bit (Q c i (m+1)) n=true := by
        rw [qRight c i m (bound _),tr,eq]
        have op (z : Nat) (hz : z<3) : z=0 ∨ z=1 ∨ z=2 := by omega
        rcases op n bn with e|e|e <;> rcases op (c i) (bound _) with g|g|g <;>
          simp [toggle,bit,g,e] <;> omega
      exact (bad i (by omega)).2 j k (by omega) jk (by omega) d
        (other _ (bound _) a) (other _ (bound _) b)
    obtain ⟨il,iu,ie⟩ := fi
    obtain ⟨jl,ju,je⟩ := fj
    obtain ⟨kl,ku,ke⟩ := fk
    have aa := sorted i j k ⟨il,iu,ie⟩ ij jk (by omega) (by omega) d b
    have bb := sorted j k (i+m) ⟨jl,ju,je⟩ jk (by omega) (by omega) (by omega) (by omega) (by omega)
    have cc := sorted k (i+m) (j+m) ⟨kl,ku,ke⟩ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    omega
  have neq1 : x≠v := by grind
  have neq2 : v≠w := by grind
  have neq3 : w≠x := by grind
  by_cases a : x<v <;> by_cases b : v<w <;> by_cases d : x<w <;>
    first | exact no _ _ _ fx fv fw (by omega) (by omega) (by omega) (by omega) (by omega)
          | exact no _ _ _ fx fw fv (by omega) (by omega) (by omega) (by omega) (by omega)
          | exact no _ _ _ fv fx fw (by omega) (by omega) (by omega) (by omega) (by omega)
          | exact no _ _ _ fv fw fx (by omega) (by omega) (by omega) (by omega) (by omega)
          | exact no _ _ _ fw fx fv (by omega) (by omega) (by omega) (by omega) (by omega)
          | exact no _ _ _ fw fv fx (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Among 4r+2 positions covered by three increasing chains is a 2r-window
with an ascending perfect matching. Extra positions are allowed. -/
private theorem threeIncreasing {r n : Nat} (hr : 0<r) (hn : 4*r+2≤n)
    (a : Fin n → Int) (inj : Function.Injective a) (k : Fin n → Fin 3)
    (chain : ∀ i j, i<j → k i=k j → a i<a j) :
    ∃ s, ∃ hs : s+2*r≤n, HasAscPairing (window a r s hs) := by
  apply Classical.byContradiction
  intro neg
  obtain ⟨col,small,can⟩ := canonical a inj k chain
  let c (i : Nat) := if h : i<n then col ⟨i,h⟩ else 0
  let v (i : Nat) := if h : i<n then a ⟨i,h⟩ else 0
  have bnd (i : Nat) : c i<3 := by dsimp [c]; split; apply small; omega
  let m := 2*r-1
  have hm : 0<m := by dsimp [m]; omega
  have eqm : m+1=2*r := by dsimp [m]; omega
  have room : m+3+(m+1)≤n := by omega
  apply maskLinear hm c bnd
  intro s hs
  have hsn : s+2*r≤n := by omega
  let xs := (ids s (m+1)).reverse
  have hmbr (i : Nat) : i∈xs ↔ s≤i ∧ i<s+(m+1) := by simp [xs,ids]
  have ord : xs.Pairwise (· > ·) := by
    rw [show xs=(ids s (m+1)).reverse by rfl,List.pairwise_reverse]
    exact List.pairwise_lt_range'
  have heq : xs.map v = (List.ofFn (window a r s hsn)).reverse := by
    rw [show xs=(ids s (m+1)).reverse by rfl,List.map_reverse]
    apply congrArg List.reverse
    apply List.ext_getElem
    · simp [ids,eqm]
    · intro i h₁ h₂
      have ir : i<2*r := by simpa using h₂
      simp [ids,window,v,show s+i<n by omega]
  have no : ¬ Cover (· < ·) (xs.map v) := by
    rw [heq]; exact fun h => neg ⟨s,hsn,h⟩
  have h := badColour v c xs ord (fun i _ => bnd i) (by
    intro i hi j hj ij le
    have im := (hmbr i).mp hi
    have jm := (hmbr j).mp hj
    have ib : i<n := by omega
    have jb : j<n := by omega
    simp [c,ib,jb] at le
    simpa [v,ib,jb] using can ⟨i,ib⟩ ⟨j,jb⟩ ij le) no (by simp [xs,ids,eqm])
  have pq : parity c xs = Q c s (m+1) := parityRev _ _
  rw [pq] at h
  exact ⟨h.1,fun i j si ij jr => h.2 i ((hmbr i).mpr ⟨si,by omega⟩)
    j ((hmbr j).mpr ⟨by omega,jr⟩) ij⟩

/-- The r=3 uniform-drift example has minimum increasing chain count eight. -/
theorem one_layer_example_exact_width :
    (∃ c : Nat → Fin 8, ∀ i j, i<j → c i=c j → oneLayerExample i<oneLayerExample j) ∧
    ¬ (∃ c : Nat → Fin 7, ∀ i j, i<j → c i=c j → oneLayerExample i<oneLayerExample j) := by
  constructor
  · refine ⟨fun i => ⟨i%8,by omega⟩,?_⟩
    intro i j ij eq
    have e : i%8=j%8 := congrArg Fin.val eq
    simp [oneLayerExample,e]; omega
  · rintro ⟨c,hc⟩
    let w (i : Fin 8) : Nat := (#[5,6,9,10,11,12,15,16] : Array Nat)[i.val]!
    have cert : ∀ i j : Fin 8, i<j → w i<w j ∧ oneLayerExample (w j)<oneLayerExample (w i) := by
      decide +kernel
    let xs := List.ofFn (fun i => c (w i))
    have nd : xs.Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj ij
      simp only [xs,List.length_ofFn] at hi hj
      let a : Fin 8 := ⟨i,hi⟩
      let b : Fin 8 := ⟨j,hj⟩
      have q := cert a b ij
      intro eq
      have same : c (w a)=c (w b) := by simpa only [xs,List.getElem_ofFn,a,b] using eq
      have := hc _ _ q.1 same
      omega
    have le := nd.length_le_of_subset (l₂ := List.finRange 7) (fun i _ => by simp)
    simp [xs] at le
private theorem ascendingLower {r : Nat} (hr : 0<r) :
    ∃ a : Fin (4*r-1) → Int, ∃ c : Fin (4*r-1) → Fin 3,
      Function.Injective a ∧ (∀ i j, i<j → c i=c j → a i<a j) ∧
      ∀ s, ∀ hs : s+2*r≤4*r-1, ¬ HasAscPairing (window a r s hs) := by
  let N := 4*r-1
  let t := 2*r-1
  let c (i : Fin N) : Fin 3 := if i.val<t then 0 else if i.val=t then 1 else 2
  let a (i : Fin N) : Int := i.val - (c i).val * (N:Int)
  have val (i : Fin N) : (c i).val = if i.val<t then 0 else if i.val=t then 1 else 2 := by
    simp [c]; split <;> (try split) <;> rfl
  have compare (i j : Fin N) (ij : i<j) : a i<a j ↔ c i=c j := by
    have bi := i.isLt; have bj := j.isLt
    simp only [a,Fin.ext_iff,val]
    change i.val<j.val at ij
    split <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> omega
  refine ⟨a,c,?_,fun i j ij cc => (compare i j ij).mpr cc,?_⟩
  · intro i j eq
    have bi := i.isLt; have bj := j.isLt
    apply Fin.ext
    simp only [a,val] at eq
    split at eq <;> (try split at eq) <;> (try split at eq) <;> (try split at eq) <;> simp_all <;> omega
  · intro s hs pair
    obtain ⟨f,h⟩ := (cover_iff_pairInvolution _ _).mp pair
    let i : Fin (2*r) := ⟨t-s,by dsimp [t]; omega⟩
    let pos (j : Fin (2*r)) : Fin N := ⟨s+j.val,by dsimp [N]; omega⟩
    have pi : (pos i).val=t := by dsimp [pos,i,t]; omega
    have unique (j : Fin (2*r)) (cc : c (pos j)=c (pos i)) : j=i := by
      have ci : (c (pos i)).val=1 := by simp [val,pi]
      have cj := (congrArg Fin.val cc).trans ci
      rw [val] at cj
      have pj : (pos j).val=t := by split at cj <;> (try split at cj) <;> omega
      apply Fin.ext
      change s+j.val=t at pj
      change s+i.val=t at pi
      omega
    obtain ⟨inv,ne,up⟩ := h i
    by_cases lt : i<f i
    · have e := up lt
      exact ne (unique _ ((compare (pos i) (pos (f i)) (by change s+i.val<s+(f i).val; omega)).mp e).symm)
    · have lt' : f i<i := by have hne : (f i).val≠i.val := fun e => ne (Fin.ext e); omega
      have e := (h (f i)).2.2 (show f i<f (f i) by rwa [inv])
      rw [inv] at e
      exact ne (unique _ ((compare (pos (f i)) (pos i) (by change s+(f i).val<s+i.val; omega)).mp e))
private theorem evenLength {xs : List Int} (h : Cover (fun _ _ => True) xs) : xs.length%2=0 := by
  induction h with
  | nil => rfl
  | @pair x xs j he _ ih =>
    simp only [List.length_eraseIdx,ite_eq_left j.isLt] at ih
    simp only [List.length_cons]
    have := j.isLt
    omega

/-- A fixed-point-free involution cannot preserve an interval of odd size. -/
private theorem oddInterval {n b u : Nat} (room : u+b≤n) (odd : b%2=1)
    (f : Fin n → Fin n) (inv : ∀ i, f (f i)=i) (ne : ∀ i, f i≠i)
    (closed : ∀ i, u≤i.val → i.val<u+b → u≤(f i).val ∧ (f i).val<u+b) : False := by
  let atI (i : Fin b) : Fin n := ⟨u+i.val,by omega⟩
  have mem (i : Fin b) := closed (atI i) (by dsimp [atI]; omega) (by dsimp [atI]; omega)
  let g (i : Fin b) : Fin b := ⟨(f (atI i)).val-u,by have := mem i; omega⟩
  have eq (i : Fin b) : atI (g i)=f (atI i) := by
    apply Fin.ext; have z := mem i
    change u+((f (atI i)).val-u)=(f (atI i)).val
    omega
  have p : PairInvolution (fun _ _ => True) (fun _ : Fin b => (0:Int)) := by
    refine ⟨g,fun i => ⟨?_,?_,fun _ => trivial⟩⟩
    · apply Fin.ext
      change (f (atI (g i))).val-u=i.val
      rw [eq,inv]; dsimp [atI]; omega
    · intro e; have h := eq i; rw [e] at h; exact ne _ h.symm
  have h := evenLength ((cover_iff_pairInvolution _ _).mpr p)
  simp at h; omega

private theorem majority {r : Nat} (f : Fin (2*r) → Fin (2*r)) (inv : ∀ i, f (f i)=i)
    (p : Fin (r+1) → Fin (2*r)) (inj : Function.Injective p)
    (apart : ∀ i j, f (p i) ≠ p j) : False := by
  let xs := List.ofFn p
  let ys := List.ofFn (fun i => f (p i))
  have nod {a b : Nat} (t : Fin a → Fin b) (h : Function.Injective t) : (List.ofFn t).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij eq
    simp only [List.getElem_ofFn] at eq
    have e := congrArg Fin.val (h eq)
    change i=j at e
    omega
  have ny := nod (fun i => f (p i)) (fun i j e => inj (by simpa only [inv] using congrArg f e))
  have nd : (xs++ys).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨nod _ inj,ny,?_⟩
    intro a ha b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    exact Ne.symm (apart j i)
  have le := nd.length_le_of_subset (l₂ := List.finRange (2*r)) (fun i _ => by simp)
  simp [xs,ys] at le
  omega

private theorem tierLift {n : Nat} (t : Nat → Nat) :
    ∃ v : Fin n → Int, Function.Injective v ∧ ∀ i j, i<j → (v i<v j ↔ t i.val≤t j.val) := by
  let v (i : Fin n) : Int := i.val+(n:Int)*t i.val
  have cmp (i j : Fin n) (lt : i<j) :
      (t i.val≤t j.val → v i<v j) ∧ (t j.val<t i.val → v j<v i) := by
    have bi := i.isLt; have bj := j.isLt
    change i.val<j.val at lt
    constructor
    · intro h
      have e := Nat.mul_le_mul_left n h
      dsimp [v]; simp only [← Int.natCast_mul]; omega
    · intro h
      have e := Nat.mul_le_mul_left n (show t j.val+1≤t i.val by omega)
      rw [Nat.mul_add,Nat.mul_one] at e
      dsimp [v]; simp only [← Int.natCast_mul]; omega
  refine ⟨v,?_,fun i j lt => ⟨fun e => by have := (cmp i j lt).2; omega,(cmp i j lt).1⟩⟩
  intro i j eq
  apply Fin.ext
  by_cases lt : i<j
  · have := cmp i j lt; omega
  by_cases gt : j<i
  · have := cmp j i gt; omega
  omega

/-- The local direction of every matched edge for a permutation lifted from tiers. -/
private theorem directions {r n : Nat} {a : Fin n → Int} {t : Nat → Nat}
    (ord : ∀ i j, i<j → (a i<a j ↔ t i.val≤t j.val))
    {s : Nat} (hs : s+2*r≤n) :
    (HasAscPairing (window a r s hs) → ∃ f : Fin (2*r) → Fin (2*r),
      (∀ i, f (f i)=i) ∧ (∀ i, f i≠i) ∧ (∀ i j, f i=j → i<j → t (s+i.val)≤t (s+j.val))) ∧
    (HasDescPairing (window a r s hs) → ∃ f : Fin (2*r) → Fin (2*r),
      (∀ i, f (f i)=i) ∧ (∀ i, f i≠i) ∧ (∀ i j, f i=j → i<j → t (s+j.val)<t (s+i.val))) := by
  let atI (i : Fin (2*r)) : Fin n := ⟨s+i.val,by omega⟩
  constructor <;> intro h <;> obtain ⟨f,hh⟩ := (cover_iff_pairInvolution _ _).mp h <;>
    refine ⟨f,fun i => (hh i).1,fun i => (hh i).2.1,?_⟩ <;>
    intro i j e ij <;> subst j <;> have he := (hh i).2.2 ij <;>
    have h := ord (atI i) (atI (f i)) (by change s+i.val<s+(f i).val; omega)
  · exact h.mp he
  · change a (atI (f i))<a (atI i) at he
    change (a (atI i)<a (atI (f i)) ↔ t (s+i.val)≤t (s+(f i).val)) at h
    omega
private theorem noDescOn {r : Nat} {f : Fin (2*r) → Fin (2*r)}
    (inv : ∀ i, f (f i)=i) (ne : ∀ i, f i≠i)
    (t : Nat → Nat) (ed : ∀ i j, f i=j → i<j → t j.val<t i.val)
    (p : Fin (r+1) → Fin (2*r)) (inc : ∀ i j, i<j → p i < p j)
    (mono : ∀ i j, i<j → t (p i).val ≤ t (p j).val) : False := by
  have cmp (i j : Fin (r+1)) (h : (i.val)<j.val) := inc i j h
  apply majority f inv p
  · intro i j eq; apply Fin.ext
    by_cases e : i.val<j.val
    · have := cmp i j e; rw [eq] at this; omega
    by_cases g : j.val<i.val
    · have := cmp j i g; rw [eq] at this; omega
    omega
  · intro i j eq
    have rev : f (p j)=p i := by have e := inv (p i); rwa [eq] at e
    by_cases ij : i<j
    · have := ed _ _ eq (inc i j ij); have := mono i j ij; omega
    by_cases ji : j<i
    · have := ed _ _ rev (inc j i ji); have := mono j i ji; omega
    have same : i=j := Fin.ext (by omega)
    exact ne _ (same ▸ eq)

private theorem ascEdge {n : Nat} {f : Fin n → Fin n} (inv : ∀ i, f (f i)=i)
    (t : Nat → Nat) (ed : ∀ i j, f i=j → i<j → t i.val≤t j.val) (i : Fin n) :
    (i.val<(f i).val → t i.val≤t (f i).val) ∧ ((f i).val<i.val → t (f i).val≤t i.val) :=
  ⟨fun lt => ed _ _ rfl lt,fun lt => ed _ _ (inv i) lt⟩

private theorem threeLowerEven {r : Nat} (hr : 2≤r) (even : r%2=0) :
    ∃ a : Fin (3*r-1) → Int, ∃ c : Fin (3*r-1) → Fin 3, IsAvoidingSeq r a ∧
      ∀ i j, i<j → c i=c j → a i<a j := by
  let t (i : Nat) := if i<r-1 then 2 else if i<2*r then 1 else 0
  obtain ⟨a,inj,ord⟩ := tierLift (n:=3*r-1) t
  let c (i : Fin (3*r-1)) : Fin 3 := ⟨t i.val,by dsimp [t]; split <;> (try split) <;> omega⟩
  refine ⟨a,c,⟨inj,?_⟩,fun i j ij cc => (ord i j ij).mpr (Nat.le_of_eq (congrArg Fin.val cc))⟩
  intro s hs good
  have off : s≤r-1 := by omega
  let b := r-1-s
  have eb : s+b=r-1 := by dsimp [b]; omega
  have ⟨up,dn⟩ := directions ord hs
  rcases good with g|g
  · obtain ⟨f,inv,ne,ed⟩ := up g
    apply oddInterval (n:=2*r) (b:=r+1) (u:=b) (by omega) (by omega) f inv ne
    intro i lo hi
    have rel := ascEdge inv (fun z => t (s+z)) ed i
    dsimp [t] at rel
    split at rel <;> (try split at rel) <;> (try split at rel) <;> (try split at rel) <;> omega
  · obtain ⟨f,inv,ne,ed⟩ := dn g
    let p (i : Fin (r+1)) : Fin (2*r) := ⟨b+i.val,by omega⟩
    apply noDescOn inv ne (fun z => t (s+z)) ed p (fun i j ij => by change b+i.val<b+j.val; omega)
    intro i j _
    change t (s+(b+i.val)) ≤ t (s+(b+j.val))
    simp [t,show ¬s+(b+i.val)<r-1 by omega,show ¬s+(b+j.val)<r-1 by omega,
      show s+(b+i.val)<2*r by omega,show s+(b+j.val)<2*r by omega]

private theorem threeLowerOdd {r : Nat} (hr : 3≤r) (odd : r%2=1) :
    ∃ a : Fin (3*r-1) → Int, ∃ c : Fin (3*r-1) → Fin 3, IsAvoidingSeq r a ∧
      ∀ i j, i<j → c i=c j → a i<a j := by
  let t (i : Nat) := if i=0 then 0 else if i<r-1 then 3 else if i=r-1 then 2 else 1
  obtain ⟨a,inj,ord⟩ := tierLift (n:=3*r-1) t
  let c (i : Fin (3*r-1)) : Fin 3 := if i.val=0 then 0 else if i.val<r-1 then 2 else if i.val=r-1 then 1 else 0
  refine ⟨a,c,⟨inj,?_⟩,?_⟩
  · intro s hs good
    have off : s≤r-1 := by omega
    have ⟨up,dn⟩ := directions ord hs
    rcases good with g|g
    · obtain ⟨f,inv,ne,ed⟩ := up g
      have edge (i : Fin (2*r)) := ascEdge inv (fun z => t (s+z)) ed i
      let b : Fin (2*r) := ⟨r-1-s,by omega⟩
      have eb : s+b.val=r-1 := by dsimp [b]; omega
      have mid (i : Fin (2*r)) (eq : s+i.val=r-1) (pos : 0<s+(f i).val) : False := by
        have rel := edge i
        have dif : (f i).val≠i.val := fun e => ne _ (Fin.ext e)
        have ct : t (s+i.val)=2 := by simp [t,eq,show r-1≠0 by omega]
        change (i.val<(f i).val → t (s+i.val)≤t (s+(f i).val)) ∧
          ((f i).val<i.val → t (s+(f i).val)≤t (s+i.val)) at rel
        rw [ct] at rel
        by_cases h : (f i).val<i.val
        · have q := rel.2 h
          have k : t (s+(f i).val)=3 := by
            simp only [t,ite_eq_right (show s+(f i).val≠0 by omega),ite_eq_left (show s+(f i).val<r-1 by omega)]
          omega
        · have q := rel.1 (by omega)
          have k : t (s+(f i).val)=1 := by
            simp only [t,ite_eq_right (show s+(f i).val≠0 by omega),ite_eq_right (show ¬s+(f i).val<r-1 by omega),
              ite_eq_right (show s+(f i).val≠r-1 by omega)]
          omega
      by_cases sz : s=0
      · subst s
        let z : Fin (2*r) := ⟨0,by omega⟩
        have pair : f b=z := by
          apply Fin.ext
          change (f b).val=0
          apply Classical.byContradiction; intro q
          exact mid b eb (by omega)
        have back : f z=b := by have h := inv b; rwa [pair] at h
        apply oddInterval (n:=2*r) (b:=r-2) (u:=1) (by omega) (by omega) f inv ne
        intro i lo hi
        have nonz : f i ≠ z := by
          intro e
          have h := inv i
          rw [e,back] at h
          have hv := congrArg Fin.val h
          omega
        have pos : 0<(f i).val := by
          apply Classical.byContradiction; intro no
          exact nonz (Fin.ext (by change (f i).val=0; omega))
        have rel := edge i
        dsimp [t] at rel
        simp only [Nat.zero_add] at rel
        split at rel <;> (try split at rel) <;> (try split at rel) <;> (try split at rel) <;>
          (try split at rel) <;> (try split at rel) <;> omega
      · exact mid b eb (by omega)
    · obtain ⟨f,inv,ne,ed⟩ := dn g
      by_cases sz : s=0
      · subst s
        let p (i : Fin (r+1)) : Fin (2*r) := ⟨if i.val=0 then 0 else r+i.val-1,by split <;> omega⟩
        apply noDescOn inv ne (fun z => t (0+z)) ed p
        · intro i j ij; change (if i.val=0 then 0 else r+i.val-1)<(if j.val=0 then 0 else r+j.val-1)
          split <;> split <;> omega
        · intro i j ij
          have v0 (z : Nat) (h : z=0) : t z=0 := by simp [t,h]
          have v1 (z : Nat) (h : r≤z) : t z=1 := by
            simp only [t,ite_eq_right (show z≠0 by omega),ite_eq_right (show ¬z<r-1 by omega),
              ite_eq_right (show z≠r-1 by omega)]
          change t (0+(p i).val)≤t (0+(p j).val)
          rw [show 0+(p i).val=(p i).val by omega,show 0+(p j).val=(p j).val by omega]
          have ji : j.val≠0 := by omega
          have pj : r≤(p j).val := by simp [p,ji]; omega
          rw [v1 _ pj]
          by_cases ii : i.val=0
          · rw [v0 _ (by simp [p,ii])]; decide
          · rw [v1 _ (by simp [p,ii]; omega)]; decide
      · let p (i : Fin (r+1)) : Fin (2*r) := ⟨r-1+i.val,by omega⟩
        apply noDescOn inv ne (fun z => t (s+z)) ed p (fun i j ij => by change r-1+i.val<r-1+j.val; omega)
        intro i j _
        change t (s+(r-1+i.val)) ≤ t (s+(r-1+j.val))
        simp [t,sz,
          show ¬s+(r-1+i.val)<r-1 by omega,show ¬s+(r-1+j.val)<r-1 by omega,
          show s+(r-1+i.val)≠r-1 by omega,show s+(r-1+j.val)≠r-1 by omega]
  · intro i j ij eq
    apply (ord _ _ ij).mpr
    dsimp [c] at eq
    dsimp [t]
    change i.val<j.val at ij
    by_cases a : i.val=0 <;> by_cases b : j.val=0 <;>
      by_cases d : i.val<r-1 <;> by_cases e : j.val<r-1 <;>
      by_cases f : i.val=r-1 <;> by_cases g : j.val=r-1 <;>
      simp only [a,b,d,e,f,g,ite_true,ite_false,show r-1≠0 by omega,Nat.lt_irrefl,eq_self] at eq ⊢ <;> (try decide) <;> omega

private theorem threeLower {r : Nat} (hr : 2≤r) :
    ∃ a : Fin (3*r-1) → Int, ∃ c : Fin (3*r-1) → Fin 3, IsAvoidingSeq r a ∧
      ∀ i j, i<j → c i=c j → a i<a j := by
  by_cases even : r%2=0
  · exact threeLowerEven hr even
  · exact threeLowerOdd (by omega) (by omega)

private theorem increasing_cover_iff {n k : Nat} {a : Fin n → Int} :
    ChainCover k 0 a ↔ ∃ c : Fin n → Fin k, ∀ i j, i<j → c i=c j → a i<a j := by
  constructor
  · rintro ⟨c,h⟩
    let f : Sum (Fin k) (Fin 0) → Fin k := Sum.elim id Fin.elim0
    have eq i : c i = Sum.inl (f (c i)) := by cases c i with
                                              | inl => rfl
                                              | inr z => exact z.elim0
    refine ⟨fun i => f (c i), fun i j ij same => ?_⟩
    have step := h i j ij ((eq i).trans ((congrArg Sum.inl same).trans (eq j).symm))
    rwa [eq i] at step
  · rintro ⟨c,h⟩
    exact ⟨fun i => .inl (c i), fun i j ij e => h i j ij (Sum.inl.inj e)⟩

theorem three_increasing_chains_asc_forced {r n : Nat} (hr : 2≤r) (hn : 4*r+2≤n)
    {a : Fin n → Int} (inj : Function.Injective a) (cover : ChainCover 3 0 a) :
    ∃ s, ∃ hs : s+2*r≤n, HasAscPairing (window a r s hs) := by
  obtain ⟨c,h⟩ := increasing_cover_iff.mp cover
  exact threeIncreasing (by omega) hn a inj c h

theorem three_increasing_chains_upper_bound {r n : Nat} (hr : 2≤r) (hn : 4*r+2≤n)
    {a : Fin n → Int} (cover : ChainCover 3 0 a) : ¬ IsAvoidingSeq r a := by
  intro av
  obtain ⟨s,hs,h⟩ := three_increasing_chains_asc_forced hr hn av.1 cover
  exact av.2 s hs (.inl h)

theorem three_increasing_chains_lower_bound {r : Nat} (hr : 2≤r) :
    ∃ a : Fin (3*r-1) → Int, ChainCover 3 0 a ∧ IsAvoidingSeq r a := by
  obtain ⟨a,c,av,h⟩ := threeLower hr
  exact ⟨a,increasing_cover_iff.mpr ⟨c,h⟩,av⟩

theorem three_increasing_chains_asc_lower_bound {r : Nat} (hr : 2≤r) :
    ∃ a : Fin (4*r-1) → Int, ChainCover 3 0 a ∧ Function.Injective a ∧
      ∀ s, ∀ hs : s+2*r≤4*r-1, ¬ HasAscPairing (window a r s hs) := by
  obtain ⟨a,c,inj,h,no⟩ := ascendingLower (r:=r) (by omega)
  exact ⟨a,increasing_cover_iff.mpr ⟨c,h⟩,inj,no⟩

#print axioms three_increasing_chains_asc_forced
#print axioms three_increasing_chains_upper_bound
#print axioms three_increasing_chains_lower_bound
#print axioms three_increasing_chains_asc_lower_bound
#print axioms one_layer_example_exact_width
#print axioms mixed_chain_crossing_cuts
#print axioms middle_band_avoiding_windows
#print axioms middle_band_no_scalar_weights
#print axioms overlap_rational_lift
#print axioms closed_walk_layered_normal_form_rat
#print axioms closed_labels_layered
#print axioms extract_avoiding_cycle
#print axioms chain_ladder_finiteness_iff

end TightPairings
