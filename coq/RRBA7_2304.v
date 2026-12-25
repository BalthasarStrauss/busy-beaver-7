(* RRBA7_2304.v — 1 machine-checked BB(7) RRBA proofs (shard 2304) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2304_00 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RD0LD_0LE0RC_1LA0LG_1RC0LA_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
