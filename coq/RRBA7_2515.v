(* RRBA7_2515.v — 1 machine-checked BB(7) RRBA proofs (shard 2515) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2515_00 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD1RD_1LF1LB_1RB1RF_1LA0RF_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
