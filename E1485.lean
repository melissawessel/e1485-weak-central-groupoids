import Std

/- The finite order spectrum of E1485. Lean 4.15, standard library only.
   A finite carrier is presented by an exhaustive list without duplicates.
   See order_iff at the end for the precise statement. -/
namespace E1485
open scoped Classical
noncomputable section
variable {α : Type}

structure Enum (α : Type) where
  all : List α
  nd : all.Nodup
  full : ∀ x, x ∈ all

namespace Enum
variable (U : Enum α)

def pick (p : α → Prop) := U.all.filter (fun x => decide (p x))
def num (p : α → Prop) := (U.pick p).length

@[simp] theorem mem_pick {x : α} {p : α → Prop} : x ∈ U.pick p ↔ p x := by
  simp [pick, U.full]

theorem nd_pick (p : α → Prop) : (U.pick p).Nodup :=
  U.nd.sublist (List.filter_sublist _)

theorem positive {p : α → Prop} {x : α} (hx : p x) : 0 < U.num p :=
  List.length_pos_of_mem ((U.mem_pick).mpr hx)

theorem bound (p : α → Prop) : U.num p ≤ U.all.length :=
  List.length_filter_le _ _

private theorem len_inj (f : α → α) {l r : List α} (nd : l.Nodup)
    (maps : ∀ x ∈ l, f x ∈ r)
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp nd
    have fx := maps x (by simp)
    have sub (y) (hy : y ∈ l) : f y ∈ r.erase (f x) := by
      apply (List.mem_erase_of_ne _).mpr (maps y (by simp [hy]))
      intro e
      exact hx ((inj y (by simp [hy]) x (by simp) e) ▸ hy)
    have h := ih hl sub (fun u hu v hv => inj u (by simp [hu]) v (by simp [hv]))
    rw [List.length_erase_of_mem fx] at h
    have := List.length_pos_of_mem fx
    simp only [List.length_cons]
    omega

theorem inj {p q : α → Prop} (f g : α → α)
    (h : ∀ x, p x → q (f x) ∧ g (f x) = x) : U.num p ≤ U.num q := by
  apply len_inj f (U.nd_pick p)
  · intro x hx
    exact U.mem_pick.mpr (h x (U.mem_pick.mp hx)).1
  · intro x hx y hy eq
    exact (h x (U.mem_pick.mp hx)).2.symm.trans
      ((congrArg g eq).trans (h y (U.mem_pick.mp hy)).2)

theorem bij {p q : α → Prop} (f g : α → α)
    (h : ∀ x, p x → q (f x) ∧ g (f x) = x)
    (k : ∀ y, q y → p (g y) ∧ f (g y) = y) : U.num p = U.num q :=
  Nat.le_antisymm (U.inj f g h) (U.inj g f k)

theorem mono {p q : α → Prop} (h : ∀ x, p x → q x) : U.num p ≤ U.num q :=
  U.inj id id (fun x hx => ⟨h x hx, rfl⟩)

theorem extNum {p q : α → Prop} (h : ∀ x, p x ↔ q x) : U.num p = U.num q :=
  congrArg U.num (funext fun x => propext (h x))

theorem add {p q : α → Prop} (h : ∀ x, p x → q x → False) :
    U.num (fun x => p x ∨ q x) = U.num p + U.num q := by
  unfold num pick
  induction U.all with
  | nil => simp
  | cons x l ih =>
    simp only [List.filter_cons]
    simp at ih
    by_cases hp : p x
    · have hq : ¬q x := h x hp
      simp [hp, hq, ih, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm]
    · by_cases hq : q x <;> simp [hp, hq, ih, Nat.add_assoc]

theorem partition (f : α → α) (k : Nat)
    (h : ∀ y, (∃ x, f x = y) → U.num (fun x => f x = y) = k) :
    U.all.length = U.num (fun y => ∃ x, f x = y) * k := by
  let p := fun y => ∃ x, f x = y
  have aux (l : List α) (nd : l.Nodup) (ok : ∀ y ∈ l, p y) :
      U.num (fun x => f x ∈ l) = l.length * k := by
    induction l with
    | nil => simp [num,pick]
    | cons y l ih =>
      obtain ⟨hy,hl⟩ := List.nodup_cons.mp nd
      have dis (x) (hx : f x = y) (hx' : f x ∈ l) : False := hy (hx ▸ hx')
      rw [U.extNum (p := fun x => f x ∈ y :: l)
        (q := fun x => f x = y ∨ f x ∈ l) (fun x => List.mem_cons)]
      rw [U.add dis, h y (ok y (by simp)), ih hl (fun z hz => ok z (by simp [hz])),
        List.length_cons, Nat.succ_mul, Nat.add_comm]
  have eq := aux (U.pick p) (U.nd_pick p) (fun _ hy => U.mem_pick.mp hy)
  have yes : (fun x => f x ∈ U.pick p) = (fun _ => True) :=
    funext fun x => propext ⟨fun _ => trivial, fun _ => U.mem_pick.mpr ⟨x,rfl⟩⟩
  rw [yes] at eq
  have ht (l : List α) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simpa [num,pick,p,ht] using eq

include U in
theorem maximum (f : α → Nat) (p : α → Prop) (hp : ∃ a, p a) :
    ∃ a, p a ∧ ∀ u, p u → f u ≤ f a := by
  have aux (n : Nat) (bound : ∀ a, p a → f a ≤ n) :
      ∃ a, p a ∧ ∀ u, p u → f u ≤ f a := by
    induction n with
    | zero =>
      obtain ⟨a,ha⟩ := hp
      exact ⟨a,ha,fun u hu => Nat.le_trans (bound u hu) (Nat.zero_le _)⟩
    | succ n ih =>
      by_cases h : ∃ a, p a ∧ f a = n+1
      · obtain ⟨a,ha,eq⟩ := h
        exact ⟨a,ha,fun u hu => eq.symm ▸ bound u hu⟩
      · apply ih
        intro a ha
        have hne : f a ≠ n+1 := fun e => h ⟨a,ha,e⟩
        have := bound a ha
        omega
  have finiteBound (l : List α) : ∃ n, ∀ x ∈ l, f x ≤ n := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨max (f a) n, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (hn x hx) (Nat.le_max_right _ _)
  obtain ⟨n,hn⟩ := finiteBound U.all
  exact aux n (fun x _ => hn x (U.full x))
end Enum

def Law (op : α → α → α) : Prop :=
  ∀ x y z, x = op (op y x) (op x (op z y))

structure Model (α : Type) where
  op : α → α → α
  law : Law op
  U : Enum α

namespace Model
variable (M : Model α)
local infixl:70 " ⋆ " => M.op

def Edge (a b : α) := ∃ z, a ⋆ z = b
def C (a b y : α) := a ⋆ y = b
def D (a b w : α) := w ⋆ b = a
def q (b : α) := M.U.num (M.C b (b ⋆ b))
def Terminal (b : α) := ∀ a c, M.Edge a b → M.Edge b c → a ⋆ c = b

variable {a b c : α}

theorem first (x z : α) : M.Edge x (x ⋆ z) := ⟨z,rfl⟩

theorem factors (x : α) : ∃ u v, u ⋆ v = x :=
  ⟨x ⋆ x, x ⋆ (x ⋆ x), (M.law x x x).symm⟩

theorem leftWitness (h : M.Edge a b) : ∃ w, w ⋆ b = a := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨u,v,rfl⟩ := M.factors z
  exact ⟨v ⋆ a, (M.law a v u).symm⟩

theorem edgeLaw (h : M.Edge a b) (x : α) : (b ⋆ x) ⋆ (x ⋆ a) = x := by
  obtain ⟨w,rfl⟩ := M.leftWitness h
  exact (M.law x b w).symm

theorem last (w y : α) : M.Edge (w ⋆ y) y := by
  obtain ⟨u,v,rfl⟩ := M.factors w
  exact ⟨y ⋆ u, M.edgeLaw (M.first u v) y⟩

theorem qpos (b : α) : 0 < M.q b :=
  M.U.positive (p := M.C b (b ⋆ b)) (x := b) rfl

theorem matchFiber (a c : α) :
    M.U.num (M.C (a ⋆ c) c) = M.U.num (M.D a (a ⋆ c)) := by
  apply M.U.bij (fun y => y ⋆ a) (fun w => c ⋆ w)
  · intro y hy
    change (a ⋆ c) ⋆ y = c at hy
    have cy : M.Edge c y := hy ▸ M.last (a ⋆ c) y
    have h := M.edgeLaw (M.first a c) y
    rw [hy] at h
    exact ⟨M.edgeLaw cy a,h⟩
  · intro w hw
    change w ⋆ (a ⋆ c) = a at hw
    have wa : M.Edge w a := ⟨_,hw⟩
    have h := M.edgeLaw (M.last a c) w
    rw [hw] at h
    exact ⟨M.edgeLaw wa c,h⟩

theorem common {d : α} (hc : M.Edge b c) (hd : M.Edge b d) :
    ∃ u, u ⋆ c = b ∧ u ⋆ d = b := by
  obtain ⟨t,ht⟩ := M.leftWitness hc
  obtain ⟨z,rfl⟩ := hd
  have h := M.edgeLaw (M.last z t) c
  rw [ht] at h
  have k := M.edgeLaw (M.last c (z ⋆ t)) b
  rw [h] at k
  exact ⟨(z ⋆ t) ⋆ b,k,M.edgeLaw (M.first z t) b⟩

theorem row (h : M.Edge b c) : M.U.num (M.C b c) = M.q b := by
  obtain ⟨u,hc,hd⟩ := M.common h (M.first b b)
  have eq₁ := M.matchFiber u c
  have eq₂ := M.matchFiber u (b ⋆ b)
  rw [hc] at eq₁
  rw [hd] at eq₂
  exact eq₁.trans eq₂.symm

theorem col (h : M.Edge a b) : M.U.num (M.D a b) = M.q b := by
  obtain ⟨z,rfl⟩ := h
  exact (M.matchFiber a z).symm.trans (M.row (M.last a z))

theorem outCount (b : α) : M.U.all.length = M.U.num (M.Edge b) * M.q b :=
  M.U.partition (fun y => b ⋆ y) (M.q b) (fun _ h => M.row h)

theorem inCount (b : α) :
    M.U.all.length = M.U.num (fun a => M.Edge a b) * M.q b := by
  have hx : M.U.num (fun a => ∃ w, w ⋆ b = a) = M.U.num (fun a => M.Edge a b) := by
    apply M.U.extNum
    intro a
    exact ⟨fun ⟨w,hw⟩ => hw ▸ M.last w b, M.leftWitness⟩
  rw [← hx]
  apply M.U.partition (fun w => w ⋆ b)
  rintro _ ⟨w,rfl⟩
  exact M.col (M.last w b)

-- Section 2. The two injections into D(a, a ⋆ c).
def Y (a b c e : α) := ∃ d, b ⋆ d = c ∧ d ⋆ a = e

theorem ysize (ab : M.Edge a b) (bc : M.Edge b c) : M.U.num (M.Y a b c) = M.q b := by
  rw [← M.row bc]
  apply M.U.bij (fun e => c ⋆ e) (fun d => d ⋆ a)
  · rintro _ ⟨d,hd,rfl⟩
    have k := M.edgeLaw ab d
    rw [hd] at k
    simp only [k]
    exact ⟨hd,True.intro⟩
  · intro d hd
    change b ⋆ d = c at hd
    have k := M.edgeLaw ab d
    rw [hd] at k
    exact ⟨⟨d,hd,rfl⟩,k⟩

theorem intoTarget (a : α) (bc : M.Edge b c) (e : α) :
    M.D a b e ∨ M.Y a b c e → M.D a (a ⋆ c) e := by
  rintro (he | ⟨d,hd,rfl⟩)
  · change e ⋆ b = a at he
    have k := M.edgeLaw bc e
    rw [he] at k
    have j := M.edgeLaw (M.first c e) a
    rw [k] at j
    exact j
  · have cd : M.Edge c d := hd ▸ M.last b d
    exact M.edgeLaw cd a

theorem twoParts (ab : M.Edge a b) (bc : M.Edge b c) (bad : a ⋆ c ≠ b) :
    M.U.num (fun e => M.D a b e ∨ M.Y a b c e) = 2 * M.q b := by
  have dis (e : α) (hx : M.D a b e) (hy : M.Y a b c e) : False := by
    obtain ⟨d,hd,ha⟩ := hy
    have de : M.Edge d e := ⟨_,ha⟩
    have h := M.edgeLaw de b
    change e ⋆ b = a at hx
    rw [hx,hd] at h
    exact bad h
  rw [M.U.add dis, M.col ab, M.ysize ab bc, Nat.two_mul]

theorem claim1 (ab : M.Edge a b) (bc : M.Edge b c) (bad : a ⋆ c ≠ b) :
    2 * M.q b ≤ M.q (a ⋆ c) := by
  rw [← M.twoParts ab bc bad, ← M.col (M.first a c)]
  exact M.U.mono (M.intoTarget a bc)

-- The eligible predecessors are precisely those admitting a bad continuation.
def Eligible (b a : α) := M.Edge a b ∧ ∃ c, M.Edge b c ∧ a ⋆ c ≠ b

theorem claim2 (b : α) (nt : ¬ M.Terminal b) : ∃ t, M.q t = 2 * M.q b := by
  have avail : ∃ a, M.Eligible b a := by
    apply Classical.byContradiction
    intro no
    apply nt
    intro a c ab bc
    exact Classical.byContradiction (fun bad => no ⟨a,ab,c,bc,bad⟩)
  obtain ⟨a,⟨ab,c,bc,bad⟩,best⟩ := M.U.maximum M.q (M.Eligible b) avail
  refine ⟨a ⋆ c, Nat.le_antisymm ?_ (M.claim1 ab bc bad)⟩
  rw [← M.twoParts ab bc bad, ← M.col (M.first a c)]
  apply M.U.mono
  intro e he
  change e ⋆ (a ⋆ c) = a at he
  by_cases hx : e ⋆ b = a
  · exact Or.inl hx
  have ea : M.Edge e a := ⟨_,he⟩
  have larger := M.claim1 ea ab hx
  have full : (e ⋆ b) ⋆ c = b := by
    apply Classical.byContradiction
    intro bad'
    have le := best (e ⋆ b) ⟨M.last e b,c,bc,bad'⟩
    have pos := M.qpos a
    omega
  have eq₁ := M.edgeLaw (M.first e b) c
  have eq₂ := M.edgeLaw (M.last a c) e
  rw [full] at eq₁
  rw [he] at eq₂
  exact Or.inr ⟨c ⋆ e,eq₁,eq₂⟩

-- Section 3. Terminal midpoints and the spectrum of orders.
theorem reachBound (n : Nat) (b : α) (h : M.U.all.length ≤ M.q b + n) :
    ∃ t j, M.Terminal t ∧ M.q t = 2^j * M.q b := by
  induction n generalizing b with
  | zero =>
    refine ⟨b,0,?_,by simp⟩
    apply Classical.byContradiction
    intro hbad
    obtain ⟨t,ht⟩ := M.claim2 b hbad
    have hbound : M.q t ≤ M.U.all.length := M.U.bound _
    have pos := M.qpos b
    omega
  | succ n ih =>
    by_cases hb : M.Terminal b
    · exact ⟨b,0,hb,by simp⟩
    obtain ⟨u,hu⟩ := M.claim2 b hb
    have pos := M.qpos b
    obtain ⟨t,j,ht,eq⟩ := ih u (by omega)
    exact ⟨t,j+1,ht,by rw [eq,hu,Nat.pow_succ,Nat.mul_assoc]⟩

theorem reach (b : α) : ∃ t j, M.Terminal t ∧ M.q t = 2^j * M.q b :=
  M.reachBound M.U.all.length b (by omega)

theorem terminalIn (hb : M.Terminal b) (ab : M.Edge a b) :
    M.U.all.length = M.q a * M.q b := by
  have eq : M.U.num (M.Edge b) = M.U.num (M.C a b) := by
    apply M.U.extNum
    intro z
    constructor
    · exact hb a z ab
    · intro hz
      change a ⋆ z = b at hz
      exact hz ▸ M.last a z
  rw [M.outCount b, eq, M.row ab]

theorem terminalOut (hb : M.Terminal b) (bc : M.Edge b c) :
    M.U.all.length = M.q c * M.q b := by
  have eq : M.U.num (fun a => M.Edge a b) = M.U.num (M.D b c) := by
    apply M.U.extNum
    intro z
    exact ⟨fun h => hb z c h bc,fun h => ⟨c,h⟩⟩
  rw [M.inCount b, eq, M.col bc]

theorem sameTerminal (ha : M.Terminal a) (hb : M.Terminal b) : M.q a = M.q b :=
  Nat.eq_of_mul_eq_mul_left (M.qpos (a ⋆ b))
    ((M.terminalOut ha (M.first a b)).symm.trans (M.terminalIn hb (M.last a b)))

theorem factor (seed : α) : ∃ m j : Nat, 0 < m ∧ M.U.all.length = 2^j * (m*m) := by
  obtain ⟨b,_,hb,_⟩ := M.reach seed
  obtain ⟨t,j,ht,he⟩ := M.reach (b ⋆ b)
  refine ⟨M.q (b ⋆ b), j, M.qpos _, ?_⟩
  calc
    M.U.all.length = M.q (b ⋆ b) * M.q b := M.terminalOut hb (M.first b b)
    _ = M.q (b ⋆ b) * (2^j * M.q (b ⋆ b)) := by rw [M.sameTerminal hb ht,he]
    _ = _ := Nat.mul_left_comm _ _ _
-- Additional statement from the end of Section 3.
-- A predecessor with maximal q among ALL predecessors sees all successors.
theorem neighbor (b : α) : ∃ a, M.U.all.length = M.q a * M.q b := by
  obtain ⟨a,ab,best⟩ := M.U.maximum M.q (fun u => M.Edge u b)
    ⟨b ⋆ b, M.last b b⟩
  have covers (d : α) (bd : M.Edge b d) : a ⋆ d = b := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨z,hz⟩ := bd
    let r := (z ⋆ a) ⋆ b
    have rb : M.Edge r b := M.last _ _
    have sub : M.U.num (fun c => M.C a b c ∨ c = d) ≤ M.U.num (M.C r b) := by
      apply M.U.mono
      rintro c (hc | rfl)
      · change a ⋆ c = b at hc
        have h := M.edgeLaw (M.last z a) c
        rw [hc] at h
        have k := M.edgeLaw (M.last c (z ⋆ a)) b
        rw [h] at k
        exact k
      · have h := M.edgeLaw (M.first z a) b
        rw [hz] at h
        exact h
    have dis : ∀ c, M.C a b c → c = d → False := by
      rintro c hc rfl
      exact bad hc
    rw [M.U.add dis, M.row ab, M.row rb] at sub
    have pos := M.U.positive (p := fun c => c = d) (x := d) rfl
    have le := best r rb
    omega
  have eq : M.U.num (M.Edge b) = M.U.num (M.C a b) := by
    apply M.U.extNum
    intro z
    constructor
    · exact covers z
    · intro h
      change a ⋆ z = b at h
      exact h ▸ M.last a z
  exact ⟨a,by rw [M.outCount b, eq, M.row ab]⟩

theorem spectrum (seed : α) : ∃ m j : Nat, 0 < m ∧ M.U.all.length = 2^j * (m*m) ∧
    ∀ k : Nat, (∃ x, M.q x = k) ↔ ∃ i : Nat, i ≤ j ∧ k = 2^i * m := by
  obtain ⟨b,_,hb,_⟩ := M.reach seed
  let w := b ⋆ b
  let m := M.q w
  have pos : 0 < m := M.qpos _
  have size : M.U.all.length = m * M.q b := M.terminalOut hb (M.first b b)
  have up (x : α) : ∃ i : Nat, M.q b = 2^i * M.q x := by
    obtain ⟨u,i,hu,eq⟩ := M.reach x
    exact ⟨i,(M.sameTerminal hb hu).trans eq⟩
  obtain ⟨j,eq⟩ := up w
  change M.q b = 2^j * m at eq
  refine ⟨m,j,pos,by rw [size,eq,Nat.mul_left_comm],?_⟩
  intro k
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,fac⟩ := M.neighbor x
    obtain ⟨i,hi⟩ := up a
    have val : M.q x = 2^i * m := by
      apply Nat.eq_of_mul_eq_mul_left (M.qpos a)
      calc
        M.q a * M.q x = m * (2^i * M.q a) := by rw [← fac,size,hi]
        _ = M.q a * (2^i * m) := by
          rw [Nat.mul_comm m, Nat.mul_assoc, Nat.mul_left_comm]
    obtain ⟨r,hr⟩ := up x
    have le : M.q x ≤ M.q b := by
      rw [hr]
      simpa using Nat.mul_le_mul_right (M.q x) (show 1 ≤ 2^r from Nat.two_pow_pos r)
    refine ⟨i,?_,val⟩
    apply Nat.le_of_not_lt
    intro lt
    rw [val,eq] at le
    exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) lt) pos) le
  · rintro ⟨i,le,rfl⟩
    induction i with
    | zero => exact ⟨w,by simp [m]⟩
    | succ i ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      have nt : ¬ M.Terminal x := by
        intro ht
        have less : 2^i * m < 2^j * m :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_of_lt (by decide) le) pos
        rw [← hx, ← eq, M.sameTerminal ht hb] at less
        exact Nat.lt_irrefl _ less
      obtain ⟨y,hy⟩ := M.claim2 x nt
      exact ⟨y,by rw [hy,hx,Nat.pow_succ,Nat.mul_comm (2^i) 2,Nat.mul_assoc]⟩

end Model

def Shape (n : Nat) : Prop := ∃ m : Nat, 0 < m ∧ (n = m^2 ∨ n = 2*m^2)

theorem shape_double {n : Nat} (h : Shape n) : Shape (2*n) := by
  obtain ⟨m,hm,h|h⟩ := h
  · exact ⟨m,hm,Or.inr (by rw [h])⟩
  · refine ⟨2*m,by omega,Or.inl ?_⟩
    rw [h,Nat.mul_pow]
    simp [← Nat.mul_assoc]

theorem shape_pow (m j : Nat) (hm : 0 < m) : Shape (2^j * (m*m)) := by
  induction j with
  | zero => exact ⟨m,hm,Or.inl (by simp [Nat.pow_two])⟩
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^j), Nat.mul_assoc]
    exact shape_double ih

theorem order_of_law (U : Enum α) (seed : α) (op : α → α → α) (law : Law op) :
    Shape U.all.length := by
  obtain ⟨m,j,hm,eq⟩ := (Model.mk op law U).factor seed
  change U.all.length = _ at eq
  rw [eq]
  exact shape_pow m j hm

-- Honest witnesses for every positive square and twice-square.
variable {β : Type}

private theorem mapND (f : α → β) (inj : ∀ x y, f x = f y → x = y)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih hl⟩
    intro h1
    obtain ⟨y,hy,e⟩ := List.mem_map.mp h1
    exact hx (inj y x e ▸ hy)

def finEnum (m : Nat) : Enum (Fin m) where
  all := List.finRange m
  nd := by
    induction m with
    | zero => simp [List.finRange]
    | succ n ih =>
      rw [List.finRange_succ]
      apply List.nodup_cons.mpr
      refine ⟨?_,mapND Fin.succ (fun _ _ h => Fin.succ_inj.mp h) ih⟩
      intro h
      obtain ⟨x,_,eq⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero x eq
  full := by
    induction m with
    | zero => exact fun x => Fin.elim0 x
    | succ n ih =>
      rw [List.finRange_succ]
      intro x
      refine Fin.cases ?_ (fun y => ?_) x
      · exact List.mem_cons_self _ _
      · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨y,ih y,rfl⟩))

def boolEnum : Enum Bool where
  all := [false,true]
  nd := by decide
  full := by decide

def cross (l : List α) (k : List β) : List (α × β) :=
  l.flatMap (fun x => k.map (Prod.mk x))

theorem crossMem (x : α) (y : β) (l : List α) (k : List β) :
    (x,y) ∈ cross l k ↔ x ∈ l ∧ y ∈ k := by
  simp [cross,List.mem_flatMap]

theorem crossLen (l : List α) (k : List β) :
    (cross l k).length = l.length * k.length := by
  induction l with
  | nil => simp [cross]
  | cons x l ih =>
    change (k.map (Prod.mk x) ++ cross l k).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def prodEnum (U : Enum α) (V : Enum β) : Enum (α × β) where
  all := cross U.all V.all
  full := fun ⟨x,y⟩ => (crossMem x y _ _).mpr ⟨U.full _,V.full _⟩
  nd := by
    have aux (l : List α) (nd : l.Nodup) : (cross l V.all).Nodup := by
      induction l with
      | nil => simp [cross]
      | cons x l ih =>
        obtain ⟨hx,hl⟩ := List.nodup_cons.mp nd
        change (V.all.map (Prod.mk x) ++ cross l V.all).Nodup
        apply List.pairwise_append.mpr
        refine ⟨mapND _ (fun _ _ h => congrArg Prod.snd h) V.nd,ih hl,?_⟩
        intro u hu v hv eq
        obtain ⟨y,_,hy⟩ := List.mem_map.mp hu
        rw [← eq,← hy] at hv
        exact hx ((crossMem x y _ _).mp hv).1
    exact aux U.all U.nd

def pairOp (x y : α × α) : α × α := (x.2,y.1)
def nand (x y : Bool) : Bool := !(x && y)

theorem pairLaw : Law (pairOp (α := α)) := by intro x y z; rfl
theorem nandLaw : Law nand := by
  intro x y z
  cases x <;> cases y <;> cases z <;> rfl

theorem prodLaw {f : α → α → α} {g : β → β → β} (hf : Law f) (hg : Law g) :
    Law (fun x y : α × β => (f x.1 y.1, g x.2 y.2)) := by
  intro x y z
  exact Prod.ext (hf x.1 y.1 z.1) (hg x.2 y.2 z.2)

def Realized (n : Nat) : Prop :=
  ∃ (α : Type) (U : Enum α) (_ : α) (op : α → α → α), Law op ∧ U.all.length = n

theorem order_iff (n : Nat) : Realized n ↔ ∃ m : Nat, 0 < m ∧ (n = m^2 ∨ n = 2*m^2) := by
  constructor
  · rintro ⟨α,U,x,op,h,rfl⟩
    exact order_of_law U x op h
  · rintro ⟨m,hm,h⟩
    let P := prodEnum (finEnum m) (finEnum m)
    let i : Fin m := ⟨0,hm⟩
    have sz : P.all.length = m^2 := by
      change (cross (List.finRange m) (List.finRange m)).length = _
      rw [crossLen,List.length_finRange,Nat.pow_two]
    rcases h with rfl | rfl
    · exact ⟨_,P,(i,i),pairOp,pairLaw,sz⟩
    · refine ⟨_,prodEnum boolEnum P,(false,i,i),_,prodLaw nandLaw pairLaw,?_⟩
      change (cross boolEnum.all P.all).length = _
      rw [crossLen,sz]
      rfl

theorem order_fin {n : Nat} (hn : 0 < n) (op : Fin n → Fin n → Fin n)
    (h : ∀ x y z, x = op (op y x) (op x (op z y))) :
    ∃ m : Nat, 0 < m ∧ (n = m^2 ∨ n = 2*m^2) := by
  have sz : (finEnum n).all.length = n := List.length_finRange _
  exact (order_iff n).mp ⟨_,finEnum n,⟨0,hn⟩,op,h,sz⟩

#print axioms Model.claim2
#print axioms Model.spectrum
#print axioms order_iff
#print axioms order_fin

end
end E1485
