(* RRBA7_1219.v — 1 machine-checked BB(7) RRBA proofs (shard 1219) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1219_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RA_0LE1RC_1RF0LD_0LG0LB_1RB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
