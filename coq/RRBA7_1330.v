(* RRBA7_1330.v — 1 machine-checked BB(7) RRBA proofs (shard 1330) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1330_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RF_1LA0LA_1LF0LA_1LC0LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
