(* RRBA7_1791.v — 1 machine-checked BB(7) RRBA proofs (shard 1791) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1791_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1RC_1RF0LE_---1RF_1LG0LG_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
