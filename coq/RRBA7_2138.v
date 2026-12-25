(* RRBA7_2138.v — 1 machine-checked BB(7) RRBA proofs (shard 2138) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2138_00 : ~halts (TM_from_str "1RB1LB_0LC0RC_1LA0RD_0RE1RC_1LF1LG_0LB0LE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
