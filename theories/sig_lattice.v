From det Require Import prelude.
From mathcomp Require Import all_ssreflect.
From det Require Import lang.

Lemma leqABBA a b:
  a <= b -> b <= a -> a = b.
Proof. by (do 2 case: maxn_idPl); rewrite// maxnC => ->. Qed.

Record is_lattice T (f : bool -> T -> T -> T):=
  mk_lattice {
    C : forall b, commutative (f b);
    A : forall b, associative (f b);
    R x : forall b, f b x x = x;
    Ab1 x y: f true x (f false x y) = x;
    Ab2 x y: f false x (f true x y) = x;
  }.

Definition is_min_switch T is_min c (s1 s2 : T) :=
  if c then if is_min then s1 else s2 else if is_min then s2 else s1 .

Definition minDF b d1 d2 :=
  is_min_switch b (d1 == Func) d1 d2.

Definition minD : is_lattice minDF.
Proof. split; move=> [][]//[]//. Qed.

Definition minB is_min s1 s2 : B :=
  match s1, s2 with
  | Exp, Exp => Exp
  | d D1, d D2 => d (minDF is_min D1 D2)
  | Var (IV v1), Var (IV v2) => is_min_switch is_min (v1 <= v2) s1 s2
  | d D1, (Var _ | Exp) => is_min_switch is_min (D1 == Func) s1 s2
  | (Exp | Var _), d D1 => is_min_switch is_min (D1 == Func) s2 s1
  | Var _, Exp => if is_min then s1 else s2
  | Exp, Var _ => if is_min then s2 else s1
  end.

Definition minBP : is_lattice minB.
Proof.
  split.
  - move=> b[[n]||f]//[[n']||f']//=.
      rewrite/is_min_switch; do 2 case: (ifP (leq _ _)) => //.
        by move=> H1 H2; rewrite (leqABBA H1 H2).
      by move=> /negbT+/negbT; rewrite -!ltnNge => H1 H2; move: (ltn_trans H1 H2); rewrite ltnn.
    by rewrite minD.(C).
  - move=> [] [[n]||[]]/= [[n']||[]] [[n'']||[]]//=; case: leqP => //= H.
    - case: leqP => /=H1; last (by rewrite H); by rewrite (leq_trans H1 H).
    - case: leqP => /= H1; first by rewrite (ltnW (leq_ltn_trans H1 H))//=H1.
      by case: leqP => /=H2; rewrite leqNgt (H,H1)/=.
    - case: leqP => /=H1; first by case: leqP => //=H2; rewrite (H,H1).
      by rewrite leqNgt (leq_ltn_trans H H1)/= leqNgt H1.
    - case: leqP => /=H1; first by rewrite leqNgt H.
      by rewrite leqNgt (ltn_trans H H1).
  - move=> [[n]||d]//=b; first by rewrite leqnn/=if_same.
    by rewrite minD.(R).
  - move=> [[n]||[]][[n']||[]]//=.
      by case: leqP => //=nn; rewrite (nn,leqnn).
    by case: leqP => //=nn; rewrite (leqnn,leqNgt)//=nn.
  - move=> [[n]||[]][[n']||[]]//=; only 2-3: by rewrite leqnn.
    by case: leqP => //=nn; rewrite (leqnn,leqNgt)//=nn.
Qed.

Fixpoint minF is_min s1 s2 : S :=
  match s1, s2 with
  | b s1, b s2 => b (minB is_min s1 s2)
  | arr input l1 r1, arr input l2 r2 => arr input (minF (~~is_min) l1 l2) (minF is_min r1 r2)
  | arr output l1 r1, arr output l2 r2 => arr output (minF is_min l1 l2) (minF is_min r1 r2)

  | arr _ _ _, b _ => is_min_switch is_min true s2 s1
  | b _, arr _ _ _ => is_min_switch is_min true s1 s2

  | arr output _ _, arr input _ _ =>  if is_min then s1 else s2
  | arr input _ _, arr output _ _ => if ~~is_min then s1 else s2
  end.

Lemma minFR l b: minF b l l = l.
  by elim: l b => //=[b|[] l Hl r Hr] []//; f_equal; rewrite// minBP.(R).
Qed.

Lemma minFAb b x y:
  minF b x (minF (~~b) x y) = x.
Proof.
  elim: x y b => [b|m l Hl r Hr] s bl/=.
    case: s => //=[b'|m l' r'].
      by case: bl => //; rewrite (minBP.(Ab2),minBP.(Ab1)).
    by case: bl => //=; rewrite // minBP.(R).
  case: m => //=; case: s => //=[b'|m l' r'].
    by case: bl => //=; f_equal; rewrite minFR.
    by case: m => //=; case: bl => //=; f_equal; rewrite//minFR.
    by case: bl => //=; f_equal; rewrite minFR.
  by case: m => //; case: bl => //=; f_equal; rewrite// minFR.
Qed.

Lemma minP : is_lattice minF.
Proof.
  split.
  - by move=> b l; elim: l b => [b|[] l Hl r Hr][]// [b1|[] l1 r1]//=; f_equal; rewrite// minBP.(C).
  - by move=> b l; elim: l b => [b|[] l Hl r Hr][]// [b1|[] l1 r1]// [b2|[] l2 r2]//=; f_equal; rewrite //minBP.(A).
  - by apply: minFR.
  - by move=> x y; move: (minFAb true) => ->. 
  - by move=> x y; move: (minFAb false) => ->. 
Qed.

Notation min := (minF true).
Notation max := (minF false).

Definition incl A B := (min A B == A).

Lemma incl_refl {r}: incl r r.
Proof. by rewrite/incl minP.(R). Qed.

Lemma incl_trans {x y z}: incl x y -> incl y z -> incl x z.
Proof.
  rewrite/incl.
  move=> /eqP<-/eqP<-.
  by rewrite -!minP.(A) minP.(R).
Qed.

Lemma min_incl {S1 S2 S3}: min S1 S2 = S3 -> (incl S3 S1).
Proof. move=> <-; rewrite /incl minP.(C) minP.(A) minP.(R)//. Qed.

Lemma incl_min {S1 S2}: (incl S1 S2) -> min S1 S2 = S1.
Proof. rewrite/incl => /eqP//. Qed.

Lemma min2_incl x y z w:
  min x y = z -> incl w x -> incl w y -> incl w z.
Proof.
  rewrite/incl.
  move=> <- /eqP <- /eqP<-.
  by rewrite -2!minP.(A) (minP.(C) _ y) -minP.(A) minP.(R) (minP.(A) _ x) minP.(R) minP.(A).
Qed.

Lemma min2_incl1 x B C D:
  min x B = C -> incl x D -> incl B D -> incl C D.
Proof.
  rewrite/incl.
  move=> <- /eqP <- /eqP<-.
  rewrite -!minP.(A) minP.(R)//.
Qed.

Lemma incl_inv {x B}: incl x B -> x = B \/ (incl B x) = false.
Proof.
  rewrite/incl => /eqP<-.
  rewrite (@minP.(C) _ B) -minP.(A) minP.(R).
  case:eqP; auto.
Qed.

Fixpoint weak_aux iw s :=
  match s with
  | b (Exp | Var _) => s
  | b (d _) => b(d(if iw then Pred else Func))
  | arr m l r => arr m (weak_aux (if m == input then ~~iw else iw) l) (weak_aux iw r)
end.

Notation weak := (weak_aux true).
Notation strong := (weak_aux false).
Section test.
  Definition SMap := 
    (arr input (arr input (b Exp) (arr output (b Exp) (b(d Func)))) (arr input (b Exp) (arr output (b Exp) (b(d Func))))).
  Definition WMap := 
    (arr input (arr input (b Exp) (arr output (b Exp) (b(d Func)))) (arr input (b Exp) (arr output (b Exp) (b(d Pred))))).
  Goal incl SMap WMap. Proof. move=>//=. Qed.
  Goal  (incl WMap SMap) = false. Proof. move=>//=. Qed.
  Goal (weak SMap) == WMap. Proof. move=> //=. Qed.
End test.

(* Lemma func_is_min {A}: incl (b (d Func)) A.
Proof. rewrite/incl/=; case: A => //=[[]]//=. Qed. *)

(* Lemma pred_is_max {A}: incl A (b (d Pred)).
Proof. rewrite/incl/=; case: A => //=[[]|]//[]//. [[|]|]//. [[|[]]|[]]//. Qed. *)

Lemma min_weak_aux b a: minF b a (weak_aux b a) = a.
Proof.
  elim: a b => [[[n]||f]|[] l Hl r Hr] bl//=; f_equal => //.
    by rewrite leqnn/= if_same.
  by case: bl => //=; case: f.
Qed.

Lemma min_strong_aux b a: minF b a (weak_aux (~~b) a) = (weak_aux (~~b) a).
Proof.
  elim: a b => [[[n]||f]|[] l Hl r Hr] bl//=; f_equal => //.
    by rewrite leqnn/= if_same.
  by case: bl => //=; case: f.
Qed.

Lemma min_weak a: min a (weak a) = a. by apply: min_weak_aux. Qed.
Lemma min_strong a: min a (strong a) = strong a. apply: (min_strong_aux true). Qed.

Lemma weak_incl {A}: incl A (weak A).
Proof. apply/eqP; apply: min_weak. Qed.

Lemma strong_incl {A}: incl (strong A) A.
Proof. apply/eqP; rewrite minP.(C); apply: min_strong. Qed.

Lemma weak2 {A}: weak (weak A) = weak A
with strong2 {A}: strong (strong A) = strong A.
Proof. all: case: A => -[]//=??; rewrite?weak2?strong2//. Qed.

(* Lemma weak_strong {A B}: weak A = weak B -> strong A = strong B
with strong_weak {A B}: strong A = strong B -> weak A = weak B.
Proof.
  - case: A => [[|[]]|[] l1 r1]; case: B => [[]|[]l2 r2]//= [H1 H2]; f_equal; auto.
  - case: A => [[|[]]|[] l1 r1]; case: B => [[]|[]l2 r2]//= [H1 H2]; f_equal; auto.
Qed. *)

Lemma min_arr s t s' t' m : min (arr m s' t') (arr m s t)  = arr m (if m == input then max s' s else min s' s) (min t' t). by case: m. Qed.
Lemma max_arr s t s' t' m : max (arr m s' t') (arr m s t)  = arr m (if m == input then min s' s else max s' s) (max t' t). by case: m. Qed.

Lemma incl_arr s t s' t' m :
  incl (arr m s' t') (arr m s t) = (if m == input then incl s s' else incl s' s) && incl t' t.
Proof.
  rewrite /incl min_arr; case: m => /=; symmetry; (repeat case: eqP); try by [|congruence].
  - by move=> + E F; rewrite E -F (minP.(C) _ s) minP.(Ab2).
  - by move=> [] <- ??; rewrite (minP.(C) _ s') minP.(Ab1).
Qed.

(* Lemma min_weakr s t : min (min s t) (weak t) = min s t
with max_strongr s t : max (max s t) (strong t) = max s t.
Proof.
  all: rewrite/min/max in min_weakr max_strongr *.
  - case: s => [[|[]]|[] f1 a1]; case: t => [[|[]]|[] f2 a2]//=; f_equal; auto;
    try by [apply max_strong|apply: min_weak].
  - case: s => [[|[]]|[] f1 a1]; case: t => [[|[]]|[] f2 a2]//=; f_equal; auto;
    try by [apply max_strong|apply: min_weak].
Qed. *)

(* Lemma incl_weakr s t : incl s t -> incl s (weak t).
Proof. move=> /eqP <-; apply/eqP/min_weakr. Qed. *)

Lemma incl_weakl t: incl (weak t) t -> weak t = t.
Proof. by move=> /eqP; rewrite minP.(C) min_weak. Qed.


Lemma min_abb a b: min (min a b) b = min a b.
Proof. rewrite -minP.(A) minP.(R)//. Qed.

Lemma max_abb a b: max (max a b) b = max a b.
Proof. by rewrite -minP.(A) (minP.(R))//. Qed.

(* Lemma inclL_max A B C: incl A C -> incl B C -> incl (max A B) C
with inclR_min A B C: incl C A -> incl C B -> incl C (min A B).
Proof.
    case: A => [[|[]]|[] f a]; case: B => [[|[]]|[] f1 a1]; 
    case: C => [[|[]]|[] f2 a2]//=; rewrite ?pred_is_max//=?max_arr/=?incl_arr//=; cycle 1;
    [|move=> /andP[H1 H2] /andP[H3 H4]; apply/andP; split; auto..];
    rewrite/incl/min/=//.
  move=> /eqP<-/eqP<-; apply/eqP.
  rewrite -!minP.(A).
  by rewrite (@minP.(A) A B) minP.(R).
Qed. *)

(* Lemma incl2_max A B C D: incl A C -> incl B D -> incl (max A B) (max C D)
with incl2_min A B C D: incl A C -> incl B D -> incl (min A B) (min C D).
Proof.
  move=> H1 H2; apply: inclL_max.
  - move: H1; rewrite /incl => /eqP <-.
    rewrite -minP.(A) minP.(Ab)//.
  - move: H2; rewrite /incl => /eqP <-.
    rewrite -minP.(A) minP.(C) minP.(Ab)//.
  move=> H1 H2; apply: inclR_min.
  - move: H1; rewrite /incl => /eqP <-.
    rewrite minP.(C) minP.(A) (@minP.(C) C) -(@minP.(A) A C C) minP.(R)//.
  - move: H2; rewrite /incl => /eqP <-.
    by rewrite -!minP.(A) minP.(R).
Qed. *)

(* Lemma inclL_min A B C: incl A C -> incl (min A B) C
with inclR_max A B C: incl A C -> incl A (max B C).
Proof.
    move=>/eqP<-; apply/eqP.
    rewrite minP.(C) minP.(A).
    by rewrite (@minP.(C) A) minP.(A) minP.(R).
  case: A => [[|[]]|[] f a]; case: C => [[|[]]|[] f2 a2]//=;
  rewrite ?max_predR ?pred_is_max ?func_is_min//=;
  case: B => [[|[]]|[] f3 a3]/=;
  rewrite ?max_arr/=?max_predL?max_funcL ?pred_is_max?incl_arr//=; cycle 2.
  - by move=> /andP[]/inclR_max->/inclR_max->.
  - by rewrite minP.(C); move=> /andP[/inclL_min->/inclR_max->]//.
  - rewrite/max/={3}/incl/=/min/=//.
Qed. *)

Lemma eq_incl x y : (incl x y && incl y x) = (x == y).
Proof.
  apply/andP/eqP => [[]|-> //]; rewrite?incl_refl//.
  by move=> /eqP<-/eqP<-; rewrite minP.(A) minP.(R) (@minP.(C) _ x) minP.(A) minP.(R).
Qed.

(* Lemma min_strong2 {A B}: strong (min (strong A) (strong B)) = (min (strong A) (strong B))
with max_weak2 {A B}: weak (max (weak A) (weak B)) = (max (weak A) (weak B)).
Proof.
  all: rewrite/min/max in min_strong2 max_weak2 *.
  - case: A => /=[[|[]]|[]s1 s2]//; case: B => /=[[|[]]|[]s3 s4]//=; rewrite ?strong2//; f_equal; auto.
  - case: A => /=[[|[]]|[]s1 s2]//; case: B => /=[[|[]]|[]s3 s4]//=; rewrite ?strong2//?weak2; f_equal; auto.
Qed. *)

(* Lemma min_weak2 {A B}: weak (min (weak A) (weak B)) = (min (weak A) (weak B))
with max_strong2 {A B}: strong (max (strong A) (strong B)) = (max (strong A) (strong B)).
Proof.
  all: rewrite/min/max in min_weak2 max_strong2 *.
  - case: A => /=[[|[]]|[]s1 s2]//; case: B => /=[[|[]]|[]s3 s4]//=; rewrite ?weak2//?strong2//; f_equal; auto.
  - case: A => /=[[|[]]|[]s1 s2]//; case: B => /=[[|[]]|[]s3 s4]//=; rewrite ?strong2//?weak2; f_equal; auto.
Qed. *)

Global Hint Resolve incl_refl : core.
(* Global Hint Resolve (minP.(R)) : core. *)

