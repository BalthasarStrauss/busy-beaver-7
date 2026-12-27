(* RRBA7_3240.v — 1 machine-checked BB(7) RRBA proofs (shard 3240) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3240_00 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LD1RC_0LE0LA_1LB0LB_1LG0RC_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
