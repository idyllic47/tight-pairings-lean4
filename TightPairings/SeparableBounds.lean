import TightPairings.MatchingDeficiency
import TightPairings.SkewMerged

/-! # Cotree decomposition and bounds for separable sequences -/

namespace TightPairings

/-- A nonempty interval obtained by joining smaller intervals ordered strictly across each cut. -/
inductive Sep (v : Nat → Int) : Nat → Nat → Prop where
  | atom (s : Nat) : Sep v s 1
  | split {s a b} (left : Sep v s a) (right : Sep v (s+a) b)
      (ordered : (∀ i<a, ∀ j<b, v (s+i)<v (s+a+j)) ∨
                 (∀ i<a, ∀ j<b, v (s+a+j)<v (s+i))) : Sep v s (a+b)

def IsSeparable {n : Nat} (a : Fin n → Int) :=
  ∃ v : Nat → Int, (∀ i, a i=v i.val) ∧ Sep v 0 n

private theorem signed_distance_sep (v : Nat → Int) (c : Int)
    {N : Nat} (hv : ∀ i : Nat, i<N → v i=(i:Int)-c ∨ v i= -((i:Int)-c))
    (inj : ∀ i j, i<N → j<N → v i=v j → i=j) (n : Nat) (hn : 0<n) (s : Nat) (room : s+n≤N) : Sep v s n := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n; exact .atom s
    · by_cases side : 2*c ≥ 2*(s:Int)+n
      · have left := hv s (by omega)
        have hb (j : Nat) (hj : j<n) := hv (s+1+j) (by omega)
        have ne (j : Nat) (hj : j<n) : v s ≠ v (s+1+j) := fun e => by
          have := inj _ _ (by omega) (by omega) e; omega
        rw [Nat.add_comm n 1]
        apply Sep.split (.atom s) (ih (by omega) (s+1) (by omega))
        rcases left with l|l
        · left; intro i hi j hj; have := hb j hj; have := ne j hj
          have e : i=0 := by omega
          subst i; simp only [Nat.add_zero]; omega
        · right; intro i hi j hj; have := hb j hj; have := ne j hj
          have e : i=0 := by omega
          subst i; simp only [Nat.add_zero]; omega
      · have last := hv (s+n) (by omega)
        have hb (i : Nat) (hi : i<n) := hv (s+i) (by omega)
        have ne (i : Nat) (hi : i<n) : v (s+i) ≠ v (s+n) := fun e => by
          have := inj _ _ (by omega) (by omega) e; omega
        apply Sep.split (ih (by omega) s (by omega)) (.atom (s+n))
        rcases last with l|l
        · left; intro i hi j hj; have := hb i hi; have := ne i hi
          have e : j=0 := by omega
          subst j; simp only [Nat.add_zero]; omega
        · right; intro i hi j hj; have := hb i hi; have := ne i hi
          have e : j=0 := by omega
          subst j; simp only [Nat.add_zero]; omega

-- The boundary can belong to any interval of the cotree.
theorem split_forces_good {r : Nat} (w : Fin (2*r) → Int)
    (cross : (∀ i j : Fin (2*r), i.val<r → r≤j.val → w i<w j) ∨
             (∀ i j : Fin (2*r), i.val<r → r≤j.val → w j<w i)) : IsGoodWindow w := by
  let mate (i : Fin (2*r)) : Fin (2*r) :=
    ⟨if i.val<r then i.val+r else i.val-r,by have := i.isLt; split <;> omega⟩
  have inv (i) : mate (mate i)=i := by
    apply Fin.ext
    dsimp [mate]
    have := i.isLt; split <;> split <;> omega
  have ne (i : Fin (2*r)) : mate i≠i := by
    intro e; have q := congrArg Fin.val e; have := i.isLt
    dsimp [mate] at q; split at q <;> omega
  have half (i : Fin (2*r)) (h : i<mate i) : i.val<r ∧ r≤(mate i).val := by
    change i.val<(mate i).val at h
    dsimp [mate] at h ⊢; split at h <;> rename_i q <;> simp [q] <;> omega
  rw [good_iff_pairInvolution]
  rcases cross with asc|desc
  · exact .inl ⟨mate,fun i => ⟨inv i,ne i,fun h => asc i _ (half i h).1 (half i h).2⟩⟩
  · exact .inr ⟨mate,fun i => ⟨inv i,ne i,fun h => desc i _ (half i h).1 (half i h).2⟩⟩

theorem avoiding_split_small {n r s a b : Nat} {p : Fin n → Int} {v : Nat → Int}
    (agrees : ∀ i : Fin n, p i=v i.val)
    (av : IsAvoidingSeq r p) (inside : s+a+b≤n)
    (ordered : (∀ i<a, ∀ j<b, v (s+i)<v (s+a+j)) ∨
               (∀ i<a, ∀ j<b, v (s+a+j)<v (s+i))) : a<r ∨ b<r := by
  apply Classical.byContradiction
  intro h
  have ha : r≤a := by omega
  have hb : r≤b := by omega
  let start := s+a-r
  have hw : start+2*r≤n := by dsimp [start]; omega
  apply av.2 start hw
  apply split_forces_good
  have atI (i : Fin (2*r)) : window p r start hw i=v (s+(a-r+i.val)) := by
    unfold window; rw [agrees]; congr 1; dsimp [start]; omega
  have atJ (j : Fin (2*r)) (hj : r≤j.val) : window p r start hw j=v (s+a+(j.val-r)) := by
    rw [atI]; congr 1; omega
  rcases ordered with inc|dec
  · left; intro i j hi hj; rw [atI i,atJ j hj]
    exact inc _ (by omega) _ (by have := j.isLt; omega)
  · right; intro i j hi hj; rw [atI i,atJ j hj]
    exact dec _ (by omega) _ (by have := j.isLt; omega)

def Ordered (v : Nat → Int) (s a b : Nat) :=
  (∀ i<a, ∀ j<b, v (s+i)<v (s+a+j)) ∨ (∀ i<a, ∀ j<b, v (s+a+j)<v (s+i))

inductive LeftWing (v : Nat → Int) (r : Nat) : Nat → Nat → Prop where
  | nil (s : Nat) : LeftWing v r s 0
  | extend {s b n} (size : 0<b ∧ b<r) (smaller : LeftWing v r (s+b) n)
      (ord : Ordered v s b n) : LeftWing v r s (b+n)

inductive RightWing (v : Nat → Int) (r : Nat) : Nat → Nat → Prop where
  | nil (s : Nat) : RightWing v r s 0
  | extend {s b n} (size : 0<b ∧ b<r) (smaller : RightWing v r s n)
      (ord : Ordered v s n b) : RightWing v r s (n+b)

private theorem sep_positive {v s n} (h : Sep v s n) : 0<n := by
  induction h <;> omega

theorem spine_decomposition {v : Nat → Int} {r n : Nat} {p : Fin n → Int}
    (hr : 2≤r) (ag : ∀ i : Fin n, p i=v i.val) (av : IsAvoidingSeq r p)
    (s m : Nat) (tree : Sep v s m) (inside : s+m≤n) :
    ∃ l c u, m=l+c+u ∧ 0<c ∧ c<r ∧ LeftWing v r s l ∧ RightWing v r (s+l+c) u := by
  induction tree with
  | atom s => exact ⟨0,1,0,by omega,by omega,by omega,.nil _,.nil _⟩
  | @split s a b ta tb ord iha ihb =>
    obtain small | small := avoiding_split_small ag av (s:=s) (a:=a) (b:=b) (by omega) ord
    · obtain ⟨l,c,u,len,pos,cr,wl,wr⟩ := ihb (by omega)
      have go : Ordered v s a l := by
        rcases ord with h|h
        · exact .inl (fun i hi j hj => h i hi j (by omega))
        · exact .inr (fun i hi j hj => h i hi j (by omega))
      refine ⟨a+l,c,u,by omega,pos,cr,.extend ⟨sep_positive ta,small⟩ wl go,?_⟩
      simpa only [Nat.add_assoc] using wr
    · obtain ⟨l,c,u,len,pos,cr,wl,wr⟩ := iha (by omega)
      have go : Ordered v (s+l+c) u b := by
        rcases ord with h|h
        · left; intro i hi j hj
          have p := h (l+c+i) (by omega) j hj
          simpa only [show s+a+j=s+l+c+u+j by omega, Nat.add_assoc] using p
        · right; intro i hi j hj
          have p := h (l+c+i) (by omega) j hj
          simpa only [show s+a+j=s+l+c+u+j by omega, Nat.add_assoc] using p
      exact ⟨l,c,u+b,by omega,pos,cr,wl,.extend ⟨sep_positive tb,small⟩ wr go⟩

theorem separable_upper_of_wing_bound {r n K : Nat} {p : Fin n → Int}
    (hr : 2≤r) (sep : IsSeparable p) (av : IsAvoidingSeq r p)
    (wings : ∀ (v : Nat → Int), (∀ i : Fin n, p i=v i.val) →
      ∀ s m, s+m≤n → (LeftWing v r s m ∨ RightWing v r s m) → m<K) :
    n < 2*K+r := by
  obtain ⟨v,ag,tree⟩ := sep
  obtain ⟨l,c,u,len,_,cr,wl,wr⟩ := spine_decomposition hr ag av 0 n tree (by omega)
  have := wings v ag 0 l (by omega) (.inl wl)
  have := wings v ag (0+l+c) u (by omega) (.inr wr)
  omega

-- All arithmetic below is over the integers, including exact matching deficiencies.
-- A suffix starting later lies inside C. An earlier suffix contains C plus at most u points.
private theorem suffix_charge (h u q : Int) (hu : 0 ≤ u) (hq : 0 ≤ q)
    (cases' : h ≤ 2*q+1 ∨ h ≤ u+(2*q+1)) :
    max 0 (h-1) ≤ u+2*q := by omega

private theorem first_adverse {A b u q lam : Int} (budget : lam≤u+2*q) :
    (b-u-2*q)+(A-b+lam) ≤ A := by omega

private theorem first_favorable {A b h lam : Int} (budget : h≤lam+1) :
    h + (A+b-lam) ≤ (A+b)+1 := by omega

private theorem union_control {D A b lam q : Int} (budget : lam≤2*q) :
    D+(b-2*q)+(A-b+lam) ≤ D+A := by omega

private theorem join_control {D A b lam h P parity : Int}
    (nonneg : 0≤lam) (px : 0≤P) (small : parity≤1) (budget : h≤lam+1) :
    max (D-b) (max (h-P) parity) + (A+b-lam) ≤ max (D+A) (A+b+1) := by omega

private theorem last_join {D A b h P : Int} (size : h≤b) (room : b≤P)
    (bad : 2 ≤ max (D-b) (max (h-P) 0)) :
    2 + (A+b) ≤ D+A := by omega

private theorem last_union {D A b q : Int} (hq : 0≤q) (bad : 2 ≤ D+b-2*q) :
    2 + (A-b) ≤ D+A := by omega

-- V takes values only at block endpoints; the time parameter counts positions.
private theorem endpoint_contraction (r T : Nat) (_hr : 0<r) (E : Nat → Prop)
    (V : Nat → Int) (last : E T)
    (initial : ∀ t, E t → t<2*r → -(2*(r:Int))<V t ∧ V t<2*(r:Int))
    (back : ∀ t, E t → 2*r≤t → t≤T →
      (∃ j, E j ∧ j<t ∧ t≤j+4*r ∧ V j<V t) ∧
      (∃ j, E j ∧ j<t ∧ t≤j+4*r ∧ V t<V j)) :
    T < 2*r+(2*r)*(4*r) := by
  have bound (t : Nat) : E t → t≤T → -(2*(r:Int))<V t ∧ V t<2*(r:Int) := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro et ht
      by_cases early : t<2*r
      · exact initial t et early
      · obtain ⟨⟨l,el,lt,_,vl⟩,⟨u,eu,ut,_,vu⟩⟩ := back t et (by omega) ht
        have lo := ih l lt el (by omega)
        have hi := ih u ut eu (by omega)
        omega
  have trace (k : Nat) : ∀ t, E t → t≤T → 2*r+k*(4*r)≤t →
      -(2*(r:Int))+k<V t ∧ V t<2*(r:Int)-k := by
    induction k with
    | zero => intro t et tT _; simpa using bound t et tT
    | succ k ih =>
      intro t et tT big
      rw [Nat.succ_mul k (4*r)] at big
      obtain ⟨⟨l,el,lt,ln,vl⟩,⟨u,eu,ut,un,vu⟩⟩ := back t et (by omega) tT
      have lo := ih l el (by omega) (by omega)
      have hi := ih u eu (by omega) (by omega)
      omega
  apply Classical.byContradiction
  intro fail
  have := trace (2*r) T last (by omega) (by omega)
  omega

def peak (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (peak f n) (f (n+1))

private theorem peak_all (f : Nat → Nat) (n : Nat) :
    (∃ i, i≤n ∧ f i=peak f n) ∧ ∀ i, i≤n → f i≤peak f n := by
  induction n with
  | zero => exact ⟨⟨0,by omega,rfl⟩,by intro i hi; simp [show i=0 from Nat.le_zero.mp hi, peak]⟩
  | succ n ih =>
    obtain ⟨⟨i,hi,hv⟩,all'⟩ := ih
    simp only [peak]
    constructor
    · by_cases h : f (n+1) ≤ peak f n
      · exact ⟨i,by omega,by omega⟩
      · exact ⟨n+1,by omega,by omega⟩
    · intro k hk
      by_cases h : k≤n
      · have := all' k h; omega
      · rw [show k=n+1 by omega]
        omega

noncomputable def charge (v : Nat → Int) (o : Bool) (s b : Nat) :=
  peak (fun i => intervalDef v o (s+i) (b-i)) b - 1

private theorem charge_suffix {v : Nat → Int} (o : Bool) (s b : Nat)
    (inj : ∀ i, s≤i → i<s+b → ∀ j, s≤j → j<s+b → v i=v j → i=j)
    (u : Nat) (ub : u≤b) :
    intervalDef v o (s+u) (b-u) ≤ charge v o s b+1 ∧
    charge v o s b + intervalDef v (!o) (s+u) (b-u) ≤ b := by
  let f (k : Nat) := intervalDef v o (s+k) (b-k)
  obtain ⟨⟨a,ab,eq⟩,major⟩ := peak_all f b
  have cap := major u ub
  change f u≤peak f b-1+1 ∧ peak f b-1+intervalDef v (!o) (s+u) (b-u)≤b
  constructor
  · omega
  · rw [← eq]
    have norm (k : Nat) (kb : k≤b) := interval_two_colors (v:=v) (s+k) (b-k)
      (by simp only [List.mem_range'_1]; intro i hi j hj e
          exact inj i (by omega) (by omega) j (by omega) (by omega) e) o
    have top := (interval_facts v (!o) (s+u) (b-u)).1
    dsimp [f]
    by_cases au : a≤u
    · have h := grow_prefix_bound (v:=v) o (s+a) (u-a) (b-u)
      rw [show u-a+(b-u)=b-a by omega,show s+a+(u-a)=s+u by omega] at h
      have := norm u ub
      omega
    · have h := grow_prefix_bound (v:=v) (!o) (s+u) (a-u) (b-a)
      rw [show a-u+(b-a)=b-u by omega,show s+u+(a-u)=s+a by omega] at h
      have := norm a ab
      omega

def dirVal (e : Bool) (z : Int) := if e then z else -z
noncomputable def afterU (v : Nat → Int) (o : Bool) (a b : Nat) (U : Int) :=
  U+dirVal o ((b:Int)-charge v o a b)
def afterV (o : Bool) (b : Nat) (U : Int) := U+dirVal o b

private theorem update_same (o : Bool) (U h : Int) :
    dirVal o (U+dirVal o h)=dirVal o U+h := by cases o <;> simp [dirVal] <;> omega
private theorem update_opp (o : Bool) (U h : Int) :
    dirVal (!o) (U+dirVal o h)=dirVal (!o) U-h := by cases o <;> simp [dirVal] <;> omega

private theorem block_join {v : Nat → Int} {o s a b} (sa : s≤a)
    (cross : ∀ i, s≤i → i<a → ∀ j, a≤j → j<a+b → orderRel o (v i) (v j)) :
    intervalDef v o s (a-s+b)=max (intervalDef v o s (a-s)-b)
      (max (intervalDef v o a b-(a-s)) ((a-s+b)%2)) := by
  have h := interval_join (v:=v) (up:=o) (s:=s) (a:=a-s) (b:=b)
    (by simpa [Nat.add_sub_of_le sa] using cross)
  simpa [Nat.add_sub_of_le sa] using h

private theorem block_union {v : Nat → Int} {o s a b} (sa : s≤a)
    (cross : ∀ i, s≤i → i<a → ∀ j, a≤j → j<a+b → orderRel o (v i) (v j)) :
    intervalDef v (!o) s (a-s+b)=intervalDef v (!o) s (a-s)+intervalDef v (!o) a b := by
  have h := interval_union (v:=v) (up:=!o) (s:=s) (a:=a-s) (b:=b)
    (by
      rw [Nat.add_sub_of_le sa]
      intro i hi ia j aj jb
      have h := cross i hi ia j aj jb
      intro opp
      cases o <;> simp only [orderRel,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at h opp <;> omega)
  simpa [Nat.add_sub_of_le sa] using h

private theorem full_step {v : Nat → Int} {e o : Bool} {s a b : Nat} {U : Int} (sa : s≤a)
    (inj : ∀ i, a≤i → i<a+b → ∀ j, a≤j → j<a+b → v i=v j → i=j)
    (cross : ∀ i, s≤i → i<a → ∀ j, a≤j → j<a+b → orderRel o (v i) (v j)) :
    (intervalDef v e s (a-s+b):Int)+dirVal e (afterU v o a b U) ≤
    max ((intervalDef v e s (a-s):Int)+dirVal e U) (dirVal e (afterV o b U)+1) := by
  have cap := charge_suffix (v:=v) o a b inj 0 (by omega)
  simp only [Nat.add_zero,Nat.sub_zero] at cap
  by_cases eq : e=o
  · subst e
    rw [block_join sa cross]
    unfold afterU afterV
    rw [update_same,update_same]
    omega
  · have eq' : e=(!o) := by cases e <;> cases o <;> simp_all
    subst e
    rw [block_union sa cross]
    unfold afterU afterV
    rw [update_opp,update_opp]
    omega

private theorem full_last {v : Nat → Int} {e o : Bool} {s a b : Nat} {U : Int} (sa : s≤a)
    (_inj : ∀ i, a≤i → i<a+b → ∀ j, a≤j → j<a+b → v i=v j → i=j)
    (cross : ∀ i, s≤i → i<a → ∀ j, a≤j → j<a+b → orderRel o (v i) (v j))
    (even : (a-s+b)%2=0) (room : b≤a-s) (bad : 2≤intervalDef v e s (a-s+b)) :
    2+dirVal e (afterV o b U)≤(intervalDef v e s (a-s):Int)+dirVal e U := by
  by_cases eq : e=o
  · subst e
    rw [block_join sa cross,even] at bad
    unfold afterV
    rw [update_same]
    have h := interval_facts v o a b
    omega
  · have eq' : e=(!o) := by cases e <;> cases o <;> simp_all
    subst e
    rw [block_union sa cross] at bad
    unfold afterV
    rw [update_opp]
    have h := interval_facts v (!o) a b
    omega

private theorem first_step {v : Nat → Int} {e o : Bool} {a b u : Nat} {U : Int}
    (cut : u≤b) (inj : ∀ i, a≤i → i<a+b → ∀ j, a≤j → j<a+b → v i=v j → i=j) :
    (intervalDef v e (a+u) (b-u):Int) + dirVal e (afterU v o a b U) ≤
    if e=o then dirVal e (afterV o b U)+1 else dirVal e U := by
  have cap := charge_suffix (v:=v) o a b inj u cut
  by_cases eq : e=o
  · subst e
    simp only [ite_true,afterU,afterV,update_same]
    omega
  · have eq' : e=(!o) := by cases e <;> cases o <;> simp_all
    rw [ite_eq_right eq, eq']
    unfold afterU
    rw [update_opp]
    omega

structure RawBlocks (v : Nat → Int) (r m : Nat) where
  k : Nat
  cut : Nat → Nat
  sign : Nat → Bool
  zero : cut 0=0
  last : cut k=m
  strict : ∀ j, j<k → cut j<cut (j+1)
  small : ∀ j, j<k → cut (j+1)-cut j<r
  ord : ∀ j, j<k → ∀ i, i<cut j → ∀ h, cut j≤h → h<cut (j+1) →
    orderRel (sign j) (v i) (v h)

structure BlockData (v : Nat → Int) (r m : Nat) extends RawBlocks v r m where
  near : ∀ j, j<k → ∀ e : Bool, sign j≠e →
    ∃ h, h≤j ∧ cut (j+1) ≤ cut h+2*r ∧ (h=0 ∨ sign (h-1)=e) ∧
      ∀ a,h≤a → a≤j → sign a≠e

private theorem cuts_mono {v r m} (B : RawBlocks v r m) {i j : Nat} (ij : i≤j) (jk : j≤B.k) :
    B.cut i≤B.cut j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases eq : i=j+1
    · simp [eq]
    · have := ih (by omega) (by omega)
      have := B.strict j (by omega)
      omega

private theorem raw_of_wing {v r s m} (w : RightWing v r s m) :
    Nonempty (RawBlocks (fun i => v (s+i)) r m) := by
  induction w with
  | nil => exact ⟨⟨0,fun _ => 0,fun _ => false,rfl,rfl,by intros;omega,
      by intros;omega,by intros;omega⟩⟩
  | @extend b n size w ord ih =>
    obtain ⟨B⟩ := ih
    have so : ∃ e : Bool, ∀ i<n, ∀ j<b, orderRel e (v (s+i)) (v (s+n+j)) := by
      rcases ord with o|o
      · exact ⟨true,o⟩
      · exact ⟨false,o⟩
    obtain ⟨e,he⟩ := so
    let C j := if j≤B.k then B.cut j else n+b
    let S j := if j<B.k then B.sign j else e
    have old j (h : j≤B.k) : C j=B.cut j := by simp [C,h]
    have end' : C (B.k+1)=n+b := by simp [C] <;> omega
    refine ⟨⟨B.k+1,C,S,by simpa [C] using B.zero,end',?_,?_,?_⟩⟩
    · intro j hj
      by_cases h : j<B.k
      · rw [old j (by omega),old _ (by omega)];exact B.strict j h
      · rw [show j=B.k by omega,old B.k (by omega),end',B.last];omega
    · intro j hj
      by_cases h : j<B.k
      · rw [old j (by omega),old _ (by omega)];exact B.small j h
      · rw [show j=B.k by omega,old B.k (by omega),end',B.last];omega
    · intro j hj i hi z low high
      by_cases h : j<B.k
      · simp only [S,h,ite_true]
        apply B.ord j h i _ z _ _
        all_goals first | rwa [old j (by omega)] at hi | rwa [old j (by omega)] at low | rwa [old _ (by omega)] at high
      · subst_vars
        have eq : j=B.k := by omega
        subst j
        rw [old _ (by omega),B.last] at hi low
        rw [end'] at high
        simp only [S,Nat.lt_irrefl,ite_false]
        simpa only [show s+n+(z-n)=s+z by omega] using he i hi (z-n) (by omega)

private theorem find_block {v r m} (B : RawBlocks v r m) (end' x : Nat)
    (ek : end'≤B.k) (hi : x<B.cut end') :
    ∃ j, j<end' ∧ B.cut j≤x ∧ x<B.cut (j+1) := by
  induction end' with
  | zero => rw [B.zero] at hi;omega
  | succ j ih =>
    by_cases h : x<B.cut j
    · obtain ⟨a,lt,lo,up⟩ := ih (by omega) h
      exact ⟨a,by omega,lo,up⟩
    · exact ⟨j,by omega,by omega,hi⟩

private theorem shifted_good {r : Nat} {v : Fin (2*r) → Int} (e : Bool)
    (pairs : ∀ (i j : Fin (2*r)), j.val=i.val+r → orderRel e (v i) (v j)) (hr : 0<r) :
    IsGoodWindow v := by
  let mate (i : Fin (2*r)) : Fin (2*r) :=
    ⟨if i.val<r then i.val+r else i.val-r,by have := i.isLt;split <;> omega⟩
  have inv (i : Fin (2*r)) : mate (mate i)=i := by
    apply Fin.ext; dsimp [mate];have := i.isLt;split <;> split <;> omega
  have ne (i : Fin (2*r)) : mate i≠i := by
    intro eq;have := congrArg Fin.val eq;dsimp [mate] at this;split at this <;> omega
  have edge (i : Fin (2*r)) (lt : i<mate i) : orderRel e (v i) (v (mate i)) := by
    apply pairs
    change i.val<(mate i).val at lt
    dsimp [mate] at lt ⊢
    split at lt <;> rename_i q <;> simp [q] <;> omega
  rw [good_iff_pairInvolution]
  cases e
  · exact .inr ⟨mate,fun i => ⟨inv i,ne i,edge i⟩⟩
  · exact .inl ⟨mate,fun i => ⟨inv i,ne i,edge i⟩⟩

private theorem run_short {v r m} (hr : 0<r) (B : RawBlocks v r m)
    (av : IsAvoidingSeq r (fun i : Fin m => v i.val)) (h j : Nat) (hj : h≤j) (jk : j<B.k)
    (e : Bool) (same : ∀ a, h≤a → a≤j → B.sign a=e) :
    B.cut (j+1)<B.cut h+2*r := by
  apply Classical.byContradiction; intro no
  have cap := cuts_mono B (i:=j+1) (j:=B.k) (by omega) (by omega)
  rw [B.last] at cap
  apply av.2 (B.cut h) (by omega)
  apply shifted_good e _ hr
  intro x y diff
  have := x.isLt
  have := y.isLt
  obtain ⟨z,zj,lo,hi⟩ := find_block B (j+1) (B.cut h+y.val) (by omega) (by omega)
  have hz : h≤z := by
    by_cases zz : z<h
    · have := cuts_mono B (i:=z+1) (j:=h) (by omega) (by omega)
      omega
    · omega
  have size := B.small z (by omega)
  have cmp := B.ord z (by omega) (B.cut h+x.val) (by omega) _ lo hi
  rw [same z hz (by omega)] at cmp
  exact cmp

private theorem wing_blocks {v r m} (hr : 2≤r) (w : RightWing v r 0 m)
    (av : IsAvoidingSeq r (fun i : Fin m => v i.val)) : Nonempty (BlockData v r m) := by
  obtain ⟨B⟩ : Nonempty (RawBlocks v r m) := by simpa using raw_of_wing w
  refine ⟨⟨B,?_⟩⟩
  intro j jk e
  induction j with
  | zero =>
    intro ne;refine ⟨0,by omega,?_,.inl rfl,by intro a lo up;simpa [show a=0 by omega] using ne⟩
    have := B.small 0 jk; omega
  | succ j ih =>
    intro ne
    by_cases prev : B.sign j=e
    · exact ⟨j+1,by omega,by have := B.small (j+1) jk;omega,.inr (by simpa using prev),
        by intro a lo up;simpa [show a=j+1 by omega] using ne⟩
    · obtain ⟨h,hj,_,anchor,rest⟩ := ih (by omega) prev
      have all' (a) (ha : h≤a) (aj : a≤j+1) : B.sign a≠e := by
        by_cases eq : a=j+1
        · simpa [eq] using ne
        · exact rest a ha (by omega)
      have allEq (a) (ha : h≤a) (aj : a≤j+1) : B.sign a=(!e) := by
        have q := all' a ha aj
        cases e <;> simpa using q
      have run := run_short (by omega) B av h (j+1) (by omega) jk (!e) allEq
      exact ⟨h,by omega,by omega,anchor,all'⟩

namespace BlockData

noncomputable def U {v r m} (B : BlockData v r m) : Nat → Int
  | 0 => 0
  | j+1 => afterU v (B.sign j) (B.cut j) (B.cut (j+1)-B.cut j) (U B j)

noncomputable def V {v r m} (B : BlockData v r m) : Nat → Int
  | 0 => 0
  | j+1 => afterV (B.sign j) (B.cut (j+1)-B.cut j) (U B j)

variable {v : Nat → Int} {r m : Nat} (B : BlockData v r m)
def InjTo (v : Nat → Int) (m : Nat) :=
  ∀ i, i<m → ∀ j, j<m → v i=v j → i=j

private theorem cutMono {i j} (ij : i≤j) (jb : j≤B.k) : B.cut i≤B.cut j := by
  exact cuts_mono B.toRawBlocks ij jb

private theorem cutBound {j} (jb : j≤B.k) : B.cut j≤m := by
  have := B.cutMono jb (by omega : B.k≤B.k)
  rwa [B.last] at this

private theorem localInj (inj : InjTo v m) {j} (h : j<B.k) :
    ∀ i, B.cut j≤i → i<B.cut j+(B.cut (j+1)-B.cut j) →
      ∀ t, B.cut j≤t → t<B.cut j+(B.cut (j+1)-B.cut j) → v i=v t → i=t := by
  have := B.strict j h
  have := B.cutBound (by omega : j+1≤B.k)
  intro i _ hi t _ ht; exact inj i (by omega) t (by omega)

private theorem chargeBound (inj : InjTo v m) {j} (h : j<B.k) :
    charge v (B.sign j) (B.cut j) (B.cut (j+1)-B.cut j) ≤ B.cut (j+1)-B.cut j := by
  have := (charge_suffix (B.sign j) (B.cut j) (B.cut (j+1)-B.cut j)
    (B.localInj inj h) 0 (by omega)).2
  omega

private theorem Ubound (inj : InjTo v m) (j) (h : j≤B.k) :
    -(B.cut j:Int)≤B.U j ∧ B.U j≤(B.cut j:Int) := by
  induction j with
  | zero => simp [U,B.zero]
  | succ j ih =>
    have := ih (by omega)
    have := B.chargeBound inj (by omega : j<B.k)
    have := B.strict j (by omega)
    dsimp only [U,afterU,dirVal]
    split <;> omega

private theorem Vbound (inj : InjTo v m) (j) (h : j≤B.k) :
    -(B.cut j:Int)≤B.V j ∧ B.V j≤(B.cut j:Int) := by
  cases j with
  | zero => simp [V,B.zero]
  | succ j =>
    have := B.Ubound inj j (by omega)
    have := B.strict j (by omega)
    dsimp only [V,afterV,dirVal]
    split <;> omega

private theorem run_start (inj : InjTo v m) (e : Bool) (h j : Nat) (hj : h≤j) (bk : j≤B.k)
    (same : h=0 ∨ B.sign (h-1)=e) (run : ∀ a, h≤a → a<j → B.sign a≠e) :
    dirVal e (B.U j) ≤ dirVal e (B.V h) := by
  induction j with
  | zero => simp [show h=0 by omega, U,V]
  | succ j ih =>
    by_cases eq : h=j+1
    · subst h; simp only [Nat.add_sub_cancel] at same
      have equal : B.sign j=e := same.resolve_left (by omega)
      simp only [U,V,afterU,afterV,equal,dirVal]
      cases e <;> simp <;> omega
    · have prev := ih (by omega) (by omega) (by
        intro a ha aj; exact run a ha (by omega))
      have ne := run j (by omega) (by omega)
      have hc := B.chargeBound inj (by omega : j<B.k)
      simp only [U,afterU]
      cases e <;> cases o : B.sign j <;> simp_all [dirVal] <;> omega

private theorem windowPrefix (inj : InjTo v m) (e : Bool) (s j : Nat)
    (bk : j≤B.k) (active : s<B.cut j) :
    ∃ p, p≤j ∧ s≤B.cut p+2*r ∧
      (intervalDef v e s (B.cut j-s):Int)+dirVal e (B.U j) ≤ dirVal e (B.V p)+1 := by
  induction j with
  | zero => rw [B.zero] at active; omega
  | succ j ih =>
    have st := B.strict j (by omega)
    let a := B.cut j
    let b := B.cut (j+1)-a
    have end' : a+b=B.cut (j+1) := by dsimp [a,b]; omega
    have size := B.small j (by omega)
    have loc := B.localInj inj (by omega : j<B.k)
    by_cases old : s<a
    · obtain ⟨p,pj,near,pr⟩ := ih (by omega) old
      have F := full_step (v:=v) (e:=e) (o:=B.sign j) (s:=s) (a:=a) (b:=b)
        (U:=B.U j) (by omega) loc (by
          intro i _ hi h ah he
          exact B.ord j (by omega) i hi h ah (by omega))
      rw [show a-s+b=B.cut (j+1)-s by omega] at F
      change (intervalDef v e s (B.cut (j+1)-s):Int)+dirVal e (B.U (j+1)) ≤
        max ((intervalDef v e s (B.cut j-s):Int)+dirVal e (B.U j)) (dirVal e (B.V (j+1))+1) at F
      by_cases jump : (intervalDef v e s (B.cut (j+1)-s):Int)+dirVal e (B.U (j+1)) ≤ dirVal e (B.V (j+1))+1
      · exact ⟨j+1,by omega,by omega,jump⟩
      · exact ⟨p,by omega,near,by omega⟩
    · have cap := charge_suffix (B.sign j) a b loc (s-a) (by omega)
      rw [show a+(s-a)=s by omega,show b-(s-a)=B.cut (j+1)-s by omega] at cap
      by_cases fav : B.sign j=e
      · refine ⟨j+1,by omega,by omega,?_⟩
        change (intervalDef v e s (B.cut (j+1)-s):Int)+dirVal e (afterU v (B.sign j) a b (B.U j)) ≤
          dirVal e (afterV (B.sign j) b (B.U j))+1
        rw [fav] at cap ⊢
        cases e <;> simp only [afterU,afterV,dirVal,Bool.false_eq_true,ite_false,ite_true] <;> omega
      · obtain ⟨h,hj,near,sg,run⟩ := B.near j (by omega) e fav
        have before := B.run_start inj e h j hj (by omega) sg (by
          intro i hi ij; exact run i hi (by omega))
        refine ⟨h,by omega,by omega,?_⟩
        have bound : (intervalDef v e s (B.cut (j+1)-s):Int)+dirVal e (afterU v (B.sign j) a b (B.U j)) ≤ dirVal e (B.U j) := by
          cases e <;> cases o : B.sign j <;> simp_all [afterU,dirVal] <;> omega
        change (intervalDef v e s (B.cut (j+1)-s):Int)+dirVal e (afterU v (B.sign j) a b (B.U j)) ≤ _
        omega

private theorem earlier (inj : InjTo v m) (e : Bool) (j : Nat) (bk : j≤B.k) (big : 2*r≤B.cut j)
    (hr : 0<r) (bad : 2≤intervalDef v e (B.cut j-2*r) (2*r)) :
    ∃ p, p<j ∧ B.cut j≤B.cut p+4*r ∧ dirVal e (B.V j)<dirVal e (B.V p) := by
  cases j with
  | zero => rw [B.zero] at big; omega
  | succ j =>
    let s := B.cut (j+1)-2*r
    let a := B.cut j
    let b := B.cut (j+1)-a
    have st := B.strict j (by omega)
    have small := B.small j (by omega)
    have end' : a+b=B.cut (j+1) := by dsimp [a,b]; omega
    have atS : s+2*r=B.cut (j+1) := by dsimp [s]; omega
    have br : b<r := small
    have active : s<a := by omega
    obtain ⟨p,pj,near,win⟩ := B.windowPrefix inj e s j (by omega) active
    have len : a-s+b=2*r := by omega
    have last := full_last (v:=v) (e:=e) (o:=B.sign j) (s:=s) (a:=a) (b:=b)
      (U:=B.U j) (by omega) (B.localInj inj (by omega : j<B.k)) (by
        intro i _ hi h ah he
        exact B.ord j (by omega) i hi h ah (by omega))
      (by rw [len]; omega) (by omega) (by rw [len]; exact bad)
    change 2+dirVal e (B.V (j+1)) ≤ (intervalDef v e s (B.cut j-s):Int)+dirVal e (B.U j) at last
    exact ⟨p,by omega,by omega,by omega⟩

private theorem Udist (inj : InjTo v m) (i j : Nat) (ij : i≤j) (bk : j≤B.k) :
    B.U j-B.U i≤(B.cut j:Int)-B.cut i ∧ B.U i-B.U j≤(B.cut j:Int)-B.cut i := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases eq : i=j+1
    · simp [eq]
    · have prev := ih (by omega) (by omega)
      have := B.strict j (by omega)
      have := B.chargeBound inj (by omega : j<B.k)
      dsimp only [U,afterU,dirVal]; split <;> omega

private theorem atBoundary (inj : InjTo v m) (j : Nat) (bk : j≤B.k) :
    B.U j-B.V j≤(B.cut j:Int) ∧ B.V j-B.U j≤(B.cut j:Int) := by
  cases j with
  | zero => simp [U,V]
  | succ j =>
    have := B.chargeBound inj (by omega : j<B.k)
    have := B.strict j (by omega)
    dsimp only [U,V,afterU,afterV,dirVal]
    split <;> omega

private theorem Vdist (inj : InjTo v m) (i j : Nat) (ij : i≤j) (bk : j≤B.k) :
    B.V j-B.V i≤(B.cut j:Int) ∧ B.V i-B.V j≤(B.cut j:Int) := by
  cases j with
  | zero => simp [show i=0 by omega]
  | succ j =>
    by_cases eq : i=j+1
    · simp [eq]
    · have prev := B.Udist inj i j (by omega) (by omega)
      have cur := B.atBoundary inj i (by omega)
      have := B.strict j (by omega)
      change B.U j+(if B.sign j then ((B.cut (j+1)-B.cut j : Nat):Int) else -((B.cut (j+1)-B.cut j : Nat):Int))-B.V i≤_ ∧ _≤_
      have f : B.V (j+1)=B.U j+(if B.sign j then ((B.cut (j+1)-B.cut j : Nat):Int) else -((B.cut (j+1)-B.cut j : Nat):Int)) := rfl
      rw [f]
      split <;> omega

include B in
private theorem bounded (hr : 2≤r) (av : IsAvoidingSeq r (fun i : Fin m => v i.val)) :
    m < 2*r+r*(4*r) := by
  have inj : InjTo v m := by
    intro i im j jm eq
    have e : (⟨i,im⟩ : Fin m)=⟨j,jm⟩ := av.1 eq
    exact congrArg Fin.val e
  have back (j : Nat) (jk : j≤B.k) (big : 2*r≤B.cut j) :
      (∃ l, l<j ∧ B.cut j≤B.cut l+4*r ∧ B.V l<B.V j) ∧
      (∃ u, u<j ∧ B.cut j≤B.cut u+4*r ∧ B.V j<B.V u) := by
    have tm := B.cutBound jk
    have bad (e : Bool) : 2≤intervalDef v e (B.cut j-2*r) (2*r) := by
      have par := (interval_facts v e (B.cut j-2*r) (2*r)).2
      have nz : intervalDef v e (B.cut j-2*r) (2*r)≠0 := by
        intro z
        exact av.2 (B.cut j-2*r) (by omega) (zero_deficiency_good z)
      omega
    constructor
    · simpa [dirVal] using B.earlier inj false j jk big (by omega) (bad false)
    · simpa [dirVal] using B.earlier inj true j jk big (by omega) (bad true)
  have extremes (j : Nat) (jk : j≤B.k) :
      ∃ l u, l≤j ∧ u≤j ∧ B.cut l<2*r ∧ B.cut u<2*r ∧ B.V l≤B.V j ∧ B.V j≤B.V u := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases small : B.cut j<2*r
      · exact ⟨j,j,by omega,by omega,small,small,by omega,by omega⟩
      · obtain ⟨⟨l,lj,_,lv⟩,⟨u,uj,_,uv⟩⟩ := back j jk (by omega)
        obtain ⟨l',_,li,_,lt,_,low,_⟩ := ih l lj (by omega)
        obtain ⟨_,u',_,ui,_,ut,_,high⟩ := ih u uj (by omega)
        exact ⟨l',u',by omega,by omega,lt,ut,by omega,by omega⟩
  have trace (k : Nat) : ∀ j, j≤B.k → 2*r+k*(4*r)≤B.cut j →
      ∃ l u, l≤j ∧ u≤j ∧ B.cut l<2*r ∧ B.cut u<2*r ∧
        B.V l+(k:Int)≤B.V j ∧ B.V j+(k:Int)≤B.V u := by
    induction k with
    | zero => intro j jk _; simpa using extremes j jk
    | succ k ih =>
      intro j jk big
      rw [Nat.succ_mul k (4*r)] at big
      obtain ⟨⟨l,lj,ln,lv⟩,⟨u,uj,un,uv⟩⟩ := back j jk (by omega)
      obtain ⟨l',_,li,_,lt,_,low,_⟩ := ih l (by omega) (by omega)
      obtain ⟨_,u',_,ui,_,ut,_,high⟩ := ih u (by omega) (by omega)
      exact ⟨l',u',by omega,by omega,lt,ut,by omega,by omega⟩
  apply Classical.byContradiction
  intro fail
  obtain ⟨l,u,li,ui,lt,ut,lo,hi⟩ := trace r B.k (by omega) (by rw [B.last]; omega)
  by_cases ord : l≤u
  · have := B.Vdist inj l u ord ui; omega
  · have := B.Vdist inj u l (by omega) li; omega

end BlockData

private theorem transport_right {u v r s n} (w : RightWing v r s n) (t : Nat)
    (eq : ∀ i<n, u (t+i)=v (s+i)) : RightWing u r t n := by
  induction w with
  | nil => exact .nil _
  | @extend b n size prev ord ih =>
    apply RightWing.extend size (ih (fun i hi => eq i (by omega)))
    rcases ord with h|h
    · left; intro i hi j hj
      rw [Nat.add_assoc t n j,eq _ (by omega),eq _ (by omega),←Nat.add_assoc]
      exact h i hi j hj
    · right; intro i hi j hj
      rw [Nat.add_assoc t n j,eq _ (by omega),eq _ (by omega),←Nat.add_assoc]
      exact h i hi j hj

private theorem left_to_right {u v r s n} (w : LeftWing v r s n) (t : Nat)
    (eq : ∀ i<n, u (t+i)=v (s+(n-1-i))) : RightWing u r t n := by
  induction w with
  | nil => exact .nil _
  | @extend s b n size prev ord ih =>
    rw [Nat.add_comm b n]
    apply RightWing.extend size (ih (by
      intro i hi
      rw [eq i (by omega)]
      congr 1;omega))
    have I (i) (hi : i<n) : u (t+i)=v (s+b+(n-1-i)) := by
      rw [eq i (by omega)];congr 1;omega
    have J (j) (hj : j<b) : u (t+n+j)=v (s+(b-1-j)) := by
      rw [Nat.add_assoc,eq _ (by omega)];congr 1;omega
    rcases ord with h|h
    · right; intro i hi j hj; rw [I i hi,J j hj];exact h _ (by omega) _ (by omega)
    · left; intro i hi j hj; rw [I i hi,J j hj];exact h _ (by omega) _ (by omega)

private theorem slice_avoids {n r s m} (p : Fin n → Int) (av : IsAvoidingSeq r p)
    (inside : s+m≤n) :
    IsAvoidingSeq r (fun i : Fin m => p ⟨s+i.val,by have := i.isLt;omega⟩) := by
  constructor
  · intro i j same
    have eq := congrArg Fin.val (av.1 same)
    exact Fin.ext (by dsimp at eq;omega)
  · intro a ha good
    apply av.2 (s+a) (by omega)
    have eq : window p r (s+a) (by omega) = window (fun i : Fin m => p ⟨s+i.val,by have := i.isLt;omega⟩) r a ha := by
      funext i;unfold window;congr 1;apply Fin.ext;dsimp;omega
    rwa [eq]

private theorem rev_avoids {n r} (p : Fin n → Int) (av : IsAvoidingSeq r p) :
    IsAvoidingSeq r (fun i => p i.rev) := by
  constructor
  · intro i j eq;simpa using congrArg Fin.rev (av.1 eq)
  · intro s hs good
    let a := n-s-2*r
    have h : a+2*r≤n := by dsimp [a];omega
    apply av.2 a h
    apply good_window_of_reverse
    have E : (fun i : Fin (2*r) => window p r a h i.rev) =
        window (fun i => p i.rev) r s hs := by
      funext i;unfold window;congr 1;apply Fin.ext
      have := i.isLt;dsimp [a,Fin.rev];omega
    rwa [E]

private theorem one_wing_suffices {r n K} {p : Fin n → Int} (hr : 2≤r)
    (sep : IsSeparable p) (av : IsAvoidingSeq r p)
    (upper : ∀ (u : Nat → Int) (m : Nat), RightWing u r 0 m →
      IsAvoidingSeq r (fun i : Fin m => u i.val) → m<K) : n<2*K+r := by
  apply separable_upper_of_wing_bound hr sep av
  intro v ag s m inside side
  let a (i : Fin m) := p ⟨s+i.val,by have := i.isLt;omega⟩
  have avoid : IsAvoidingSeq r a := slice_avoids p av inside
  rcases side with h|h
  · let u (i : Nat) := v (s+(m-1-i))
    apply upper u m (left_to_right h 0 (by simp [u]))
    have eq : (fun i : Fin m => u i.val)=(fun i : Fin m => a i.rev) := by
      funext i;simp only [a,u,ag];congr 2;dsimp [Fin.rev];omega
    rw [eq];exact rev_avoids a avoid
  · let u (i : Nat) := v (s+i)
    apply upper u m (transport_right h 0 (by simp [u]))
    have eq : (fun i : Fin m => u i.val)=a := by funext i;simp [a,u,ag]
    rwa [eq]

namespace BlockData
variable {v : Nat → Int} {r m : Nat} (B : BlockData v r m)
/-- A reset within the window can use one unit of slack. Walking back
    before its start uses an adverse first suffix and needs no slack. -/
private theorem prefixMargin (inj : InjTo v m) (e : Bool) (s j : Nat)
    (bk : j≤B.k) (active : s<B.cut j) :
    ∃ p, p≤j ∧ s≤B.cut p+2*r ∧
      (s≤B.cut p ∨ (intervalDef v e s (B.cut j-s):Int)+dirVal e (B.U j) ≤ dirVal e (B.V p)) ∧
      (intervalDef v e s (B.cut j-s):Int)+dirVal e (B.U j) ≤ dirVal e (B.V p)+1 := by
  induction j with
  | zero => rw [B.zero] at active; omega
  | succ j ih =>
    have st := B.strict j (by omega)
    let a := B.cut j
    let b := B.cut (j+1)-a
    have end' : a+b=B.cut (j+1) := by dsimp [a,b]; omega
    have size := B.small j (by omega)
    have loc := B.localInj inj (by omega : j<B.k)
    by_cases old : s<a
    · obtain ⟨p,pj,near,margin,pr⟩ := ih (by omega) old
      have F := full_step (v:=v) (e:=e) (o:=B.sign j) (s:=s) (a:=a) (b:=b)
        (U:=B.U j) (by omega) loc (by
          intro i _ hi h ah he
          exact B.ord j (by omega) i hi h ah (by omega))
      rw [show a-s+b=B.cut (j+1)-s by omega] at F
      change (intervalDef v e s (B.cut (j+1)-s):Int)+dirVal e (B.U (j+1)) ≤
        max ((intervalDef v e s (B.cut j-s):Int)+dirVal e (B.U j)) (dirVal e (B.V (j+1))+1) at F
      by_cases jump : (intervalDef v e s (B.cut (j+1)-s):Int)+dirVal e (B.U (j+1)) ≤ dirVal e (B.V (j+1))+1
      · exact ⟨j+1,by omega,by omega,Or.inl (by omega),jump⟩
      · exact ⟨p,by omega,near,by omega,by omega⟩
    · have cap := charge_suffix (B.sign j) a b loc (s-a) (by omega)
      rw [show a+(s-a)=s by omega,show b-(s-a)=B.cut (j+1)-s by omega] at cap
      by_cases fav : B.sign j=e
      · refine ⟨j+1,by omega,by omega,Or.inl (by omega),?_⟩
        change (intervalDef v e s (B.cut (j+1)-s):Int)+dirVal e (afterU v (B.sign j) a b (B.U j)) ≤
          dirVal e (afterV (B.sign j) b (B.U j))+1
        rw [fav] at cap ⊢
        cases e <;> simp only [afterU,afterV,dirVal,Bool.false_eq_true,ite_false,ite_true] <;> omega
      · obtain ⟨h,hj,near,sg,run⟩ := B.near j (by omega) e fav
        have before := B.run_start inj e h j hj (by omega) sg (by
          intro i hi ij; exact run i hi (by omega))
        
        have bound : (intervalDef v e s (B.cut (j+1)-s):Int)+dirVal e (afterU v (B.sign j) a b (B.U j)) ≤ dirVal e (B.U j) := by
          cases e <;> cases o : B.sign j <;> simp_all [afterU,dirVal] <;> omega

        change (intervalDef v e s (B.cut (j+1)-s):Int)+dirVal e (B.U (j+1)) ≤ dirVal e (B.U j) at bound
        exact ⟨h,by omega,by omega,Or.inr (by omega),by omega⟩
private theorem weightedEarlier (inj : InjTo v m) (e : Bool) (j : Nat) (bk : j≤B.k) (big : 2*r≤B.cut j)
    (hr : 0<r) (bad : 2≤intervalDef v e (B.cut j-2*r) (2*r)) :
    ∃ p, p<j ∧ (B.cut j≤B.cut p+2*r ∨
      (B.cut j≤B.cut p+4*r ∧ dirVal e (B.V j)+2≤dirVal e (B.V p))) ∧ dirVal e (B.V j)<dirVal e (B.V p) := by
  cases j with
  | zero => rw [B.zero] at big; omega
  | succ j =>
    let s := B.cut (j+1)-2*r
    let a := B.cut j
    let b := B.cut (j+1)-a
    have st := B.strict j (by omega)
    have small := B.small j (by omega)
    have end' : a+b=B.cut (j+1) := by dsimp [a,b]; omega
    have atS : s+2*r=B.cut (j+1) := by dsimp [s]; omega
    have br : b<r := small
    have active : s<a := by omega
    obtain ⟨p,pj,near,margin,win⟩ := B.prefixMargin inj e s j (by omega) active
    have len : a-s+b=2*r := by omega
    have last := full_last (v:=v) (e:=e) (o:=B.sign j) (s:=s) (a:=a) (b:=b)
      (U:=B.U j) (by omega) (B.localInj inj (by omega : j<B.k)) (by
        intro i _ hi h ah he
        exact B.ord j (by omega) i hi h ah (by omega))
      (by rw [len]; omega) (by omega) (by rw [len]; exact bad)
    change 2+dirVal e (B.V (j+1)) ≤ (intervalDef v e s (B.cut j-s):Int)+dirVal e (B.U j) at last
    exact ⟨p,by omega,by omega,by omega⟩

include B in
private theorem weightedBound (hr : 2≤r) (av : IsAvoidingSeq r (fun i : Fin m => v i.val)) :
    m < 2*r+r*(2*r) := by
  have inj : InjTo v m := by
    intro i im j jm eq
    have e : (⟨i,im⟩ : Fin m)=⟨j,jm⟩ := av.1 eq
    exact congrArg Fin.val e

  let H (e : Bool) j := dirVal e (B.V j)
  have trace (e : Bool) (j : Nat) (jk : j≤B.k) :
      ∃ p, p≤j ∧ B.cut p<2*r ∧
        (B.cut j:Int) ≤ B.cut p + (2*r:Int)*(H e p-H e j) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases small : B.cut j<2*r
      · exact ⟨j,by omega,small,by simp⟩
      have tm := B.cutBound jk
      have par := (interval_facts v e (B.cut j-2*r) (2*r)).2
      have nz : intervalDef v e (B.cut j-2*r) (2*r)≠0 := by
        intro z
        exact av.2 (B.cut j-2*r) (by omega) (zero_deficiency_good z)
      obtain ⟨i,ij,dist,lt⟩ := B.weightedEarlier inj e j jk (by omega) (by omega) (by omega)
      obtain ⟨p,pi,smallp,bound⟩ := ih i ij (by omega)
      refine ⟨p,by omega,smallp,?_⟩
      have step : (B.cut j:Int) ≤ B.cut i + (2*r:Int)*(H e i-H e j) := by
        change H e j < H e i at lt
        rcases dist with near|⟨near,two⟩
        · have gap : (1:Int)≤H e i-H e j := by omega
          have := Int.mul_le_mul_of_nonneg_left gap (by omega : 0≤(2*r:Int))
          omega
        · change H e j+2≤H e i at two
          have gap : (2:Int)≤H e i-H e j := by omega
          have := Int.mul_le_mul_of_nonneg_left gap (by omega : 0≤(2*r:Int))
          omega
      grind
  obtain ⟨l,lk,lt,lo⟩ := trace false B.k (by omega)
  obtain ⟨u,uk,ut,hi⟩ := trace true B.k (by omega)
  simp [H,dirVal,B.last] at lo hi
  have span : B.V u-B.V l < (2*r:Int) := by
    by_cases ord : l≤u
    · have := B.Vdist inj l u ord uk; omega
    · have := B.Vdist inj u l (by omega) lk; omega
  have prod := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt span) (by omega : 0≤(2*r:Int))
  grind
end BlockData

/-- Bound each wing by tracing weighted predecessors through its block decomposition. -/
theorem separable_weighted_upper_bound {r n : Nat} {p : Fin n → Int} (hr : 2≤r)
    (sep : IsSeparable p) (av : IsAvoidingSeq r p) : n < 4*r*r+5*r := by
  have h := one_wing_suffices (K:=2*r+r*(2*r)) hr sep av (by
    intro v m w a
    obtain ⟨B⟩ := wing_blocks hr w a
    exact B.weightedBound hr a)
  grind

namespace BlockData
variable {v : Nat → Int} {r m : Nat} (B : BlockData v r m)

/-- A window crossing the reference cut either contains its last block, or
    starts inside that block. The charge inequality absorbs the defect in
    both cases, with a cost bounded by the larger of r and the prefix length. -/
private theorem anchor {i s : Nat} (inj : InjTo v m) (e : Bool) (ib : i≤B.k)
    (hs : s≤B.cut i) :
    (intervalDef v e s (B.cut i-s):Int)+dirVal e (B.U i) ≤
    dirVal e (B.V i)+max (r:Int) (B.cut i-s : Nat) := by
  cases i with
  | zero =>
    have := B.zero
    have := (interval_facts v e s (B.cut 0-s)).1
    cases e <;> simp [U,V,dirVal] <;> omega
  | succ i =>
    let a := B.cut i
    let b := B.cut (i+1)-a
    have st := B.strict i (by omega)
    have sm := B.small i (by omega)
    have en : a+b=B.cut (i+1) := by dsimp [a,b]; omega
    have small : b<r := sm
    have cap := charge_suffix (B.sign i) a b (B.localInj inj (by omega)) (s-a) (by omega)
    have trivial := (interval_facts v e s (B.cut (i+1)-s)).1
    have bound : (intervalDef v (!(B.sign i)) s (B.cut (i+1)-s):Int)+charge v (B.sign i) a b ≤
        max (r:Int) (B.cut (i+1)-s : Nat) := by
      by_cases sa : s≤a
      · have h := grow_prefix_bound (v:=v) (!(B.sign i)) s (a-s) b
        rw [show a-s+b=B.cut (i+1)-s by omega,show s+(a-s)=a by omega] at h
        rw [show s-a=0 by omega] at cap
        simp only [Nat.add_zero,Nat.sub_zero] at cap
        omega
      · rw [show a+(s-a)=s by omega,show b-(s-a)=B.cut (i+1)-s by omega] at cap
        omega
    change _ + dirVal e (afterU v (B.sign i) a b (B.U i)) ≤ dirVal e (afterV (B.sign i) b (B.U i))+_
    cases e <;> cases o : B.sign i <;> simp_all only [Bool.not_true,Bool.not_false,afterU,afterV,dirVal,ite_true,ite_false,Bool.false_eq_true] <;> omega

private theorem gapAt {i} (inj : InjTo v m) (ib : i≤B.k) (e : Bool) :
    dirVal e (B.U i) ≤ dirVal e (B.V i)+r := by
  cases i with
  | zero => simp [U,V,dirVal]
  | succ i =>
    have cb := B.chargeBound inj (by omega : i<B.k)
    have := B.small i (by omega)
    cases e <;> cases o : B.sign i <;> simp [U,V,afterU,afterV,dirVal,o] at cb ⊢ <;> omega

private theorem capPrefix (inj : InjTo v m) (e : Bool) (i j s : Nat) (C : Int)
    (ij : i≤j) (jk : j≤B.k) (active : s<B.cut j)
    (caps : ∀ k, i≤k → k≤j → dirVal e (B.V k)≤C ∧ dirVal e (B.U k)≤C) :
    (intervalDef v e s (B.cut j-s):Int)+dirVal e (B.U j) ≤
    max (C+1) (dirVal e (B.V i)+max (r:Int) (B.cut i-s : Nat)) := by
  induction j with
  | zero =>
    rw [B.zero] at active
    omega
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i; have := B.anchor inj e jk (by omega : s≤B.cut (j+1)); omega
    have caps' := caps j (by omega) (by omega)
    have endcap := caps (j+1) ij (by omega)
    let a := B.cut j
    let b := B.cut (j+1)-a
    have st := B.strict j (by omega)
    have en : a+b=B.cut (j+1) := by dsimp [a,b]; omega
    have loc := B.localInj inj (by omega : j<B.k)
    by_cases old : s<a
    · have prev := ih (by omega) (by omega) old (fun k h g => caps k h (by omega))
      have F := full_step (v:=v) (e:=e) (o:=B.sign j) (s:=s) (a:=a) (b:=b)
        (U:=B.U j) (by omega) loc (by
          intro x _ hx z hz he
          exact B.ord j (by omega) x hx z hz (by omega))
      rw [show a-s+b=B.cut (j+1)-s by omega] at F
      change _ + dirVal e (B.U (j+1)) ≤ max ((intervalDef v e s (B.cut j-s):Int)+dirVal e (B.U j)) (dirVal e (B.V (j+1))+1) at F
      omega
    · have F := first_step (v:=v) (e:=e) (o:=B.sign j) (a:=a) (b:=b) (u:=s-a)
        (U:=B.U j) (by omega) loc
      rw [show a+(s-a)=s by omega,show b-(s-a)=B.cut (j+1)-s by omega] at F
      change _ + dirVal e (B.U (j+1)) ≤ (if e=B.sign j then dirVal e (B.V (j+1))+1 else dirVal e (B.U j)) at F
      split at F <;> omega

/-- In a first violation at t, the prefix estimate forces the window to
    start more than 3r/2 before the reference cut. The endpoint speed and
    the U/V gap force t to be more than r/2 after that cut. -/
private theorem tailSpan (inj : InjTo v m) (av : IsAvoidingSeq r (fun t : Fin m => v t.val))
    (e : Bool) (i j : Nat) (ij : i≤j) (jk : j≤B.k) (late : 2*r≤B.cut i) :
    let C := dirVal e (B.V i)+(3*(r:Int))/2
    dirVal e (B.V j)≤C ∧ dirVal e (B.U j)≤C := by
  dsimp only
  let C := dirVal e (B.V i)+(3*(r:Int))/2
  change dirVal e (B.V j)≤C ∧ dirVal e (B.U j)≤C
  induction j using Nat.strongRecOn with
  | ind t ih =>
    by_cases eq : i=t
    · subst t; have := B.gapAt inj jk e; dsimp [C]; omega
    obtain ⟨j,rfl⟩ : ∃ j,t=j+1 := ⟨t-1,by omega⟩
    let a := B.cut j
    let b := B.cut (j+1)-a
    let s := B.cut (j+1)-2*r
    have mo := B.cutMono (by omega : i≤j) (by omega : j≤B.k)
    have st := B.strict j (by omega)
    have sm := B.small j (by omega)
    have en : a+b=B.cut (j+1) := by dsimp [a,b]; omega
    have atS : s+2*r=B.cut (j+1) := by dsimp [s]; omega
    have size : b<r := sm
    have len : a-s+b=2*r := by omega
    have loc := B.localInj inj (by omega : j<B.k)
    have tm := B.cutBound jk
    have nz : intervalDef v e s (2*r)≠0 := by
      intro z; exact av.2 s (by omega) (zero_deficiency_good z)
    have par := (interval_facts v e s (2*r)).2
    have last := full_last (v:=v) (e:=e) (o:=B.sign j) (s:=s) (a:=a) (b:=b)
      (U:=B.U j) (by omega) loc (by
        intro x _ hx z hz he
        exact B.ord j (by omega) x hx z hz (by omega))
      (by rw [len]; omega) (by omega) (by rw [len]; omega)
    change 2+dirVal e (B.V (j+1)) ≤ (intervalDef v e s (B.cut j-s):Int)+dirVal e (B.U j) at last
    have pref := B.capPrefix inj e i j s C (by omega) (by omega) (by dsimp [a] at *; omega)
      (fun k h g => ih k (by omega) h (by omega))
    have gap := B.gapAt inj (by omega : i≤B.k) e
    have dist := B.Udist inj i j (by omega) (by omega)
    have speed : dirVal e (B.V (j+1)) ≤ dirVal e (B.U i)+(B.cut (j+1):Int)-B.cut i := by
      cases e <;> cases o : B.sign j <;> simp [V,afterV,dirVal,o] <;> omega
    have vc : dirVal e (B.V (j+1))≤C := by dsimp [C] at *; omega
    have prev := (ih j (by omega) (by omega) (by omega)).2
    have cb := B.chargeBound inj (by omega : j<B.k)
    refine ⟨vc,?_⟩
    cases e <;> cases o : B.sign j <;> simp [V,U,afterU,afterV,dirVal,o] at cb vc prev ⊢ <;> omega
include B in
/-- Stop the two weighted traces below time 6r. The longest single step
    costs at most 4r, so both stopping times are still in the tail. -/
private theorem tailBound (hr : 2≤r) (av : IsAvoidingSeq r (fun i : Fin m => v i.val)) :
    2*m < 12*r+3*r*r := by
  have inj : InjTo v m := by
    intro i im j jm eq
    have e : (⟨i,im⟩ : Fin m)=⟨j,jm⟩ := av.1 eq
    exact congrArg Fin.val e

  by_cases short : m<6*r
  · omega
  let H (e : Bool) j := dirVal e (B.V j)
  have trace (e : Bool) (j : Nat) (jk : j≤B.k) (late : 2*r≤B.cut j) :
      ∃ p, p≤j ∧ 2*r≤B.cut p ∧ B.cut p<6*r ∧
        (B.cut j:Int) ≤ B.cut p + (2*r:Int)*(H e p-H e j) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases small : B.cut j<6*r
      · exact ⟨j,by omega,late,small,by simp⟩
      have tm := B.cutBound jk
      have par := (interval_facts v e (B.cut j-2*r) (2*r)).2
      have nz : intervalDef v e (B.cut j-2*r) (2*r)≠0 := by
        intro z
        exact av.2 (B.cut j-2*r) (by omega) (zero_deficiency_good z)
      obtain ⟨i,ij,dist,lt⟩ := B.weightedEarlier inj e j jk (by omega) (by omega) (by omega)
      obtain ⟨p,pi,latep,smallp,bound⟩ := ih i ij (by omega) (by omega)
      refine ⟨p,by omega,latep,smallp,?_⟩
      have step : (B.cut j:Int) ≤ B.cut i + (2*r:Int)*(H e i-H e j) := by
        change H e j < H e i at lt
        rcases dist with near|⟨near,two⟩
        · have gap : (1:Int)≤H e i-H e j := by omega
          have := Int.mul_le_mul_of_nonneg_left gap (by omega : 0≤(2*r:Int))
          omega
        · change H e j+2≤H e i at two
          have gap : (2:Int)≤H e i-H e j := by omega
          have := Int.mul_le_mul_of_nonneg_left gap (by omega : 0≤(2*r:Int))
          omega
      grind
  obtain ⟨l,lk,ll,lt,lo⟩ := trace false B.k (by omega) (by rw [B.last]; omega)
  obtain ⟨u,uk,ul,ut,hi⟩ := trace true B.k (by omega) (by rw [B.last]; omega)
  simp [H,dirVal,B.last] at lo hi

  have span : 2*(B.V u-B.V l) ≤ (3*r:Int) := by
    by_cases ord : l≤u
    · have h := (B.tailSpan inj av true l u ord uk ll).1; simp [dirVal] at h; omega
    · have h := (B.tailSpan inj av false u l (by omega) lk ul).1; simp [dirVal] at h; omega
  have prod := Int.mul_le_mul_of_nonneg_left span (by omega : 0≤(r:Int))
  grind
end BlockData

/-- Bound each wing by the span of its late block endpoints. -/
theorem separable_tail_upper_bound {r n : Nat} {p : Fin n → Int} (hr : 2≤r)
    (sep : IsSeparable p) (av : IsAvoidingSeq r p) : n < 3*r*r+13*r+1 := by
  have h := one_wing_suffices (K:=(12*r+3*r*r+1)/2) hr sep av (by
    intro v m w a
    obtain ⟨B⟩ := wing_blocks hr w a
    have := B.tailBound hr a
    omega)
  have two : 2*((12*r+3*r*r+1)/2) ≤ 12*r+3*r*r+1 := by omega
  grind

def ForbiddenFour (a b c d : Int) : Prop :=
  (b<d ∧ d<a ∧ a<c) ∨ (c<a ∧ a<d ∧ d<b)

private theorem cotree_excludes {v : Nat → Int} {s n} (h : Sep v s n) :
    ∀ i j k l, s≤i → i<j → j<k → k<l → l<s+n →
    ¬ ForbiddenFour (v i) (v j) (v k) (v l) := by
  induction h with
  | atom s => intros; omega
  | @split s a b left right ord leftIH rightIH =>
    intro i j k l lo ij jk kl hi bad
    by_cases allL : l<s+a
    · exact leftIH i j k l lo ij jk kl allL bad
    by_cases allR : s+a≤i
    · exact rightIH i j k l allR ij jk kl (by omega) bad
    have lift (R : Int → Int → Prop)
        (e : ∀ i<a, ∀ j<b, R (v (s+i)) (v (s+a+j))) (x y : Nat)
        (h : s≤x ∧ x<s+a ∧ s+a≤y ∧ y<s+a+b) : R (v x) (v y) := by
      have q := e (x-s) (by omega) (y-(s+a)) (by omega)
      simpa only [show s+(x-s)=x by omega,show s+a+(y-(s+a))=y by omega] using q
    rcases ord with up|down
    all_goals
      first | have e := lift (· < ·) up | have e := lift (· > ·) down
      have a1 := e i j
      have a2 := e i k
      have a3 := e i l
      have a4 := e j k
      have a5 := e j l
      have a6 := e k l
      unfold ForbiddenFour at bad
      omega

theorem separable_excludes_2413_3142 {n : Nat} {p : Fin n → Int} (h : IsSeparable p)
    (i j k l : Fin n) (ij : i<j) (jk : j<k) (kl : k<l) :
    ¬ ForbiddenFour (p i) (p j) (p k) (p l) := by
  obtain ⟨v,agree,tree⟩ := h
  simp only [agree]
  exact cotree_excludes tree i.val j.val k.val l.val (by omega) ij jk kl (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonseparable_f7_witness_94 : ∃ w : Fin 94 → Int, IsAvoidingSeq 7 w ∧ ¬ IsSeparable w := by
  let seed (i : Fin 28) : Int :=
    #[20, 19, 18, 17, 16, 15, 14, 0, 1, 2, 11, 12, 13, 21, 22, 10, 9, 8, 7, 6,
      3, 4, 5, 23, 24, 25, 26, 27][i.val]!
  have av : IsAvoidingSeq 7 seed := by
    apply avoiding_of_test <;> decide +kernel
  have left : InitialRun 7 seed := .inr (by decide +kernel)
  have right : TerminalRun 7 seed := .inl (by decide +kernel)
  obtain ⟨w,avoids,embed,_,_⟩ := attach_wings_avoids (by decide) (by decide) seed av left right
  refine ⟨w,avoids,?_⟩
  intro sep
  let j (i : Fin 28) : Fin 94 := ⟨wingLength 7+i.val,by unfold wingLength; omega⟩
  have eq (i : Fin 28) : w (j i)=seed i := embed i
  have no := separable_excludes_2413_3142 sep (j 0) (j 7) (j 13) (j 15) (by decide) (by decide) (by decide)
  rw [eq,eq,eq,eq] at no
  exact no (by unfold ForbiddenFour; decide +kernel)

def ContainsFour {M : Nat} (p : Fin M → Int) :=
  ∃ i j k l : Fin M, i<j ∧ j<k ∧ k<l ∧ ForbiddenFour (p i) (p j) (p k) (p l)

private theorem neg_four {M : Nat} {p : Fin M → Int} (h : ContainsFour p) :
    ContainsFour (fun i => -p i) := by
  obtain ⟨i,j,k,l,ij,jk,kl,bad⟩ := h
  exact ⟨i,j,k,l,ij,jk,kl,by dsimp [ForbiddenFour] at *; omega⟩

private theorem cast_four {M N : Nat} (eq : M=N) {p : Fin M → Int} (h : ContainsFour p) :
    ContainsFour (fun i : Fin N => p (i.cast eq.symm)) := by cases eq; exact h

private theorem embed_four {M N t : Nat} {p : Fin M → Int} {w : Fin N → Int}
    (sz : t+M≤N) (eq : ∀ i : Fin M, w ⟨t+i.val,by have := i.isLt; omega⟩=p i)
    (h : ContainsFour p) : ContainsFour w := by
  obtain ⟨i,j,k,l,ij,jk,kl,bad⟩ := h
  let f (x : Fin M) : Fin N := ⟨t+x.val,by have := x.isLt; omega⟩
  have mono (x y : Fin M) (lt : x<y) : f x<f y := by
    change t+x.val<t+y.val; exact Nat.add_lt_add_left lt t
  exact ⟨f i,f j,f k,f l,mono _ _ ij,mono _ _ jk,mono _ _ kl,by simpa only [f,eq] using bad⟩

private theorem final_four {r M a : Nat} {p : Fin M → Int} {w : Fin (M+r) → Int}
    (av : IsAvoidingSeq r p) (spec : HasPrefixSpec r a p) (room : a+4≤r) (apos : 0<a)
    (eq : ∀ i : Fin M, w ⟨r+i.val,by omega⟩=((r:Int)+1)*p i)
    (layout : PrependLayout (r:=r) 0 w) : ContainsFour w := by
  obtain ⟨size,_,inc,_,rank⟩ := spec
  let A : Fin M := ⟨0,by omega⟩
  let B : Fin M := ⟨r+1,by omega⟩
  let C : Fin M := ⟨r-2,by omega⟩
  let D : Fin M := ⟨r-1,by omega⟩
  let f (i : Fin M) : Fin (M+r) := ⟨r+i.val,by have := i.isLt; omega⟩
  let y : Fin (M+r) := ⟨0,by omega⟩
  have ab : p A<p B := (rank A B (by simp [A]) rfl).mpr apos
  have notcb : ¬p C<p B := fun h => by
    have := (rank C B (by simp [C]) rfl).mp h
    dsimp [C] at this; omega
  have cb : p C≠p B := fun h => by
    have := congrArg Fin.val (av.1 h)
    dsimp [C,B] at this; omega
  have pos : 0<(r:Int)+1 := by omega
  have comp (i j : Fin M) (h : p i<p j) : w (f i)<w (f j) := by
    dsimp [f]; rw [eq,eq]; exact Int.mul_lt_mul_of_pos_left h pos
  have low := layout.2.2.2.1 rfl y (f C) (by dsimp [y];omega) rfl
  have high := layout.2.2.2.2 rfl y (f D) (by dsimp [y];omega) rfl
  have a1 := comp A B ab
  have a2 := comp B C (by omega)
  refine ⟨y,f A,f D,f B,?_,?_,?_,Or.inl ⟨a1,by omega,high⟩⟩
  all_goals change _ < _; simp [y,f,A,D,B,Fin.lt_def]; omega
private theorem avoiding_cast {r u v : Nat} (len : u = v) {a : Fin u → Int}
    (av : IsAvoidingSeq r a) : IsAvoidingSeq r (fun i : Fin v => a (i.cast len.symm)) := by
  cases len; exact av

private def EndResultWithPattern {r M : Nat} (p : Fin M → Int) (t : Nat) :=
  ∃ w : Fin (M+t) → Int, IsAvoidingSeq r w ∧ ContainsFour w ∧ InitialRun r w ∧
    ∃ K : Int, 0 < K ∧ ∀ i : Fin M, w ⟨t+i.val,by omega⟩ = K*p i

private theorem iterate_end {r : Nat} (k : Nat) (hk : 1 ≤ k) {M a : Nat} (p : Fin M → Int)
    (av : IsAvoidingSeq r p) (spec : HasPrefixSpec r a p) (room : a+iterationSlack k ≤ r) (apos : 0<a) :
    ∃ w : Fin (M+k*r) → Int, IsAvoidingSeq r w ∧ ContainsFour w ∧ InitialRun r w ∧
      ∃ K : Int, 0 < K ∧ ∀ i : Fin M, w ⟨k*r+i.val,by omega⟩ = K*p i := by
  induction k generalizing M a with
  | zero => omega
  | succ k ih =>
    by_cases zero : k = 0
    · subst k
      simp [iterationSlack] at room
      obtain ⟨w,hw,run,eq,layout⟩ := final_prepend_step p av spec room
      change EndResultWithPattern (r := r) p (1*r)
      rw [Nat.one_mul]
      exact (show ∃ w : Fin (M+r) → Int, IsAvoidingSeq r w ∧ ContainsFour w ∧ InitialRun r w ∧
        ∃ K : Int, 0<K ∧ ∀ i : Fin M, w ⟨r+i.val,by omega⟩ = K*p i from
          ⟨w,hw,final_four av spec room apos eq layout,.inr run,(r:Int)+1,by omega,eq⟩)
    · have pow : 0 < 2^k := Nat.pow_pos (by decide)
      have slack : iterationSlack (k+1) = 2*iterationSlack k+2 := by
        simp only [iterationSlack,Nat.pow_succ,Nat.mul_comm (2^k) 2]; omega
      have pow2 : 2 ≤ 2^k := by
        cases k with
        | zero => omega
        | succ j => have := Nat.pow_pos (a := 2) (n := j) (by decide); rw [Nat.pow_succ]; omega
      obtain ⟨u,hu,us,ue,_⟩ := upper_prepend_step p av spec (ell := iterationSlack k)
        (by unfold iterationSlack; omega) (by omega)
      obtain ⟨v,hv,vpat,vr,K,Kpos,ve⟩ := ih (by omega) (fun i => -u i) (avoiding_neg hu) us (by omega) (by omega)
      have len : M+r+k*r = M+(k+1)*r := by rw [Nat.succ_mul]; omega
      let w (i : Fin (M+(k+1)*r)) := -v (i.cast len.symm)
      refine ⟨w,avoiding_cast len (avoiding_neg hv),cast_four len (neg_four vpat),?_,K*((r:Int)+1),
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

theorem nonseparable_iterated_witness (r k : Nat) (hk : 1 ≤ k) (hr : 6*2^k-3 ≤ r) :
    ∃ a : Fin (2*r*r+(2*k-1)*r+7-6*2^k-r%2) → Int, IsAvoidingSeq r a ∧ ¬ IsSeparable a := by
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
  obtain ⟨u,hu,_,left,K,pos,ue⟩ := iterate_end k hk p hp ps (by change r-d+d ≤ r; omega) (by change 0<r-d; omega)
  have sp := reverse_spec (by omega) pt pos ue
  obtain ⟨v,hv,vpat,first,J,jpos,ve⟩ := iterate_end k hk _ (avoiding_rev_neg hu) sp (by change r-d+d ≤ r; omega) (by change 0<r-d; omega)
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
  obtain ⟨w,hw,embed,_,_⟩ := attach_wings_avoids (by omega) (by omega) v hv first last
  have prod := Nat.add_mul (r-2) 2 r
  rw [show r-2+2=r by omega] at prod
  have pos' : r ≤ (r-2)*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ r-2 by omega)
  have km := Nat.add_mul (2*k-1) 1 r
  rw [show 2*k-1+1=2*k by omega,Nat.one_mul,Nat.mul_assoc] at km
  have len : M+k*r+k*r+2*wingLength r = 2*r*r+(2*k-1)*r+7-6*2^k-r%2 := by
    simp only [M,wingLength,Nat.mul_assoc,d,iterationSlack]
    omega
  have hpat := embed_four (t:=wingLength r) (w:=w) (p:=v) (by omega) embed vpat
  obtain ⟨i,j,k,l,ij,jk,kl,pat⟩ := cast_four len hpat
  exact ⟨_,avoiding_cast len hw,fun h => separable_excludes_2413_3142 h i j k l ij jk kl pat⟩

theorem separable_upper_bound {r n : Nat} {a : Fin n → Int} (hr : 2≤r)
    (sep : IsSeparable a) (av : IsAvoidingSeq r a) :
    n < min (4*r*r+5*r) (3*r*r+13*r+1) :=
  Nat.lt_min.mpr ⟨separable_weighted_upper_bound hr sep av, separable_tail_upper_bound hr sep av⟩

theorem separable_lower_bound (r : Nat) (hr : 3≤r) :
    ∃ a : Fin (2*r*r-3*r+3-r%2) → Int, IsSeparable a ∧ IsAvoidingSeq r a := by
  obtain ⟨a,av,c,h⟩ := general_lower_bound_signed_distance r hr
  let N := 2*r*r-3*r+3-r%2
  let v (i : Nat) := if hi : i<N then a ⟨i,hi⟩ else 0
  have pos : 0<N := by
    have := Nat.mul_le_mul_right r (show 4≤2*r by omega)
    dsimp [N]; omega
  refine ⟨a, ⟨v, fun i => by simp only [v,dite_eq_left (show i.val<N from i.isLt)], signed_distance_sep v c (N:=N) ?_ ?_ N pos 0 (by omega)⟩, av⟩
  · intro i hi; simpa only [v,dite_eq_left hi] using h ⟨i,hi⟩
  · intro i j hi hj eq
    simp only [v,dite_eq_left hi,dite_eq_left hj] at eq
    exact congrArg Fin.val (av.1 eq)

#print axioms separable_excludes_2413_3142
#print axioms split_forces_good
#print axioms avoiding_split_small
#print axioms spine_decomposition
#print axioms separable_upper_of_wing_bound
#print axioms separable_weighted_upper_bound
#print axioms separable_tail_upper_bound
#print axioms separable_upper_bound
#print axioms separable_lower_bound
#print axioms nonseparable_f7_witness_94
#print axioms nonseparable_iterated_witness

end TightPairings
