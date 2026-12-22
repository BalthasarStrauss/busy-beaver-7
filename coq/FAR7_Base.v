(* FAR7_Base.v — Shared BB(7) explicit-DFA FAR framework built on ccz181078/busycoq PR #126 *)
From BusyCoq Require Export Individual72 CTL HashTable Helper.
From Coq Require Export List ZArith String PArray PrimInt63.
Require Uint63.
Export ListNotations.

Module DH7 := DHTMFromTM BB72.

Module ExplicitDFA <: CTLCtx Uint63_K DH7.TMCtx.
  Local Open Scope uint63_scope.
  Definition config_t := list (Uint63.int * Uint63.int).
  Definition global_state_t := (PArray.array Uint63.int * PArray.array Uint63.int)%type.
  Definition global_state_init (cfg : config_t) : global_state_t :=
    let n := Uint63.of_Z (Z.of_nat (List.length cfg)) in
    let a0 := PArray.make n 0 in
    let a1 := PArray.make n 0 in
    let fix fill (i : Uint63.int) (l : config_t) x0 x1 : global_state_t :=
      match l with
      | [] => (x0, x1)
      | (d0, d1) :: r => fill (Uint63.add i 1) r (PArray.set x0 i d0) (PArray.set x1 i d1)
      end in
    fill 0 cfg a0 a1.
  Definition dfa_state_0 : Uint63_K.K := 0.
  Definition dfa_trans (k : Uint63_K.K) (v : BB72.Sym) (_ : dir) (gs : global_state_t) :=
    let '(a0, a1) := gs in
    let k' := match v with S0 => PArray.get a0 k | S1 => PArray.get a1 k end in
    (k', gs).
End ExplicitDFA.

Module FarCheck := FAR Uint63_K DH7.TMCtx ExplicitDFA.

Ltac check_mirror_id7 :=
  split;
  [intros q s Htr; destruct q, s; cbv in Htr |- *; congruence
  |intros q s w d q' Htr; destruct q, s; cbv in Htr |- *; inversion Htr; subst; reflexivity].

Lemma prove_far7_orig : forall (tm : TM) (dfa : ExplicitDFA.config_t) (maxS maxT T : N),
  FarCheck.FAR_decide_nonhalt tm dfa maxS maxT T = true ->
  ~halts tm c0.
Proof.
  intros tm dfa maxS maxT T H.
  rewrite halts_halts'. apply DH7.map_nonhalt.
  rewrite <- FarCheck.TM.halts_halts'.
  exact (FarCheck.FAR_decide_nonhalt_spec tm dfa maxS maxT T H).
Qed.

Lemma prove_far7_mir : forall (tm tm_m : TM) (dfa : ExplicitDFA.config_t) (maxS maxT T : N),
  Perm (flip tm) tm_m (fun q => q) ->
  FarCheck.FAR_decide_nonhalt tm_m dfa maxS maxT T = true ->
  ~halts tm c0.
Proof.
  intros tm tm_m dfa maxS maxT T HP Hdec Hhalt.
  apply flip_halts in Hhalt.
  apply (perm_nonhalt _ _ _ A tape0 HP (prove_far7_orig tm_m dfa maxS maxT T Hdec)).
  exact Hhalt.
Qed.
