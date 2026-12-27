(* RRBA7_3138.v — 1 machine-checked BB(7) RRBA proofs (shard 3138) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3138_00 : ~halts (TM_from_str "1RB0RB_1LB1RC_1LG1RD_0LE1LA_0RA1LF_---0LG_1LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
