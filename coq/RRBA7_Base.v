(* RRBA7_Base.v — Shared BB(7) RRBA framework built on ccz181078/busycoq (BB72 + RRBA) *)
From Coq Require Export NArith ZArith String.
From BusyCoq Require Export RRBA BB72 Individual72.

Module RRBA72 := RRBA BB72.

Lemma halts_IR7 : forall tm, halts tm c0 -> RRBA72.TM.halts tm RRBA72.TM.c0.
Proof. intros tm H. apply RRBA72.TM.halts_halts'. apply halts_halts' in H. exact H. Qed.

Ltac check_mirror_id7_rrba :=
  split;
  [intros q s Htr; destruct q, s; cbv in Htr |- *; congruence
  |intros q s w d q' Htr; destruct q, s; cbv in Htr |- *; inversion Htr; subst; reflexivity].

Theorem rrba72_loop1_correct : forall tm (min_b : nat * nat) (n_skip k : nat) (maxT : N),
  RRBA72.decide_loop2 tm (RRBA72.nat2int (fst min_b), RRBA72.nat2int (snd min_b)) 1%nat n_skip true
    (Uint63.of_Z (Z.of_nat k)) (Uint63.of_Z (Z.of_N maxT)) = true ->
  ~ halts tm c0.
Proof.
  intros tm min_b n_skip k maxT H Hh.
  exact (RRBA72.decide_loop1_spec' tm min_b n_skip k maxT H (halts_IR7 tm Hh)).
Qed.

Theorem rrba72_loop2_correct : forall tm (min_b : nat * nat) (n_skip k : nat) (maxT : N),
  RRBA72.decide_loop2 tm (RRBA72.nat2int (fst min_b), RRBA72.nat2int (snd min_b)) 1%nat n_skip false
    (Uint63.of_Z (Z.of_nat k)) (Uint63.of_Z (Z.of_N maxT)) = true ->
  ~ halts tm c0.
Proof.
  intros tm min_b n_skip k maxT H Hh.
  exact (RRBA72.decide_loop2_spec' tm min_b n_skip k maxT H (halts_IR7 tm Hh)).
Qed.

Theorem rrba72_loop1_mir : forall (tm tm_m : TM) (min_b : nat * nat) (n_skip k : nat) (maxT : N),
  Perm (flip tm) tm_m (fun q => q) ->
  RRBA72.decide_loop2 tm_m (RRBA72.nat2int (fst min_b), RRBA72.nat2int (snd min_b)) 1%nat n_skip true
    (Uint63.of_Z (Z.of_nat k)) (Uint63.of_Z (Z.of_N maxT)) = true ->
  ~ halts tm c0.
Proof.
  intros tm tm_m min_b n_skip k maxT HP Hdec Hh.
  apply flip_halts in Hh.
  apply (perm_nonhalt _ _ _ A tape0 HP (rrba72_loop1_correct tm_m min_b n_skip k maxT Hdec)).
  exact Hh.
Qed.

Theorem rrba72_loop2_mir : forall (tm tm_m : TM) (min_b : nat * nat) (n_skip k : nat) (maxT : N),
  Perm (flip tm) tm_m (fun q => q) ->
  RRBA72.decide_loop2 tm_m (RRBA72.nat2int (fst min_b), RRBA72.nat2int (snd min_b)) 1%nat n_skip false
    (Uint63.of_Z (Z.of_nat k)) (Uint63.of_Z (Z.of_N maxT)) = true ->
  ~ halts tm c0.
Proof.
  intros tm tm_m min_b n_skip k maxT HP Hdec Hh.
  apply flip_halts in Hh.
  apply (perm_nonhalt _ _ _ A tape0 HP (rrba72_loop2_correct tm_m min_b n_skip k maxT Hdec)).
  exact Hh.
Qed.
