(* RRBA7_1326.v — 1 machine-checked BB(7) RRBA proofs (shard 1326) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1326_00 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD0LF_0RF1LE_0LG0LD_1RC1RA_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
