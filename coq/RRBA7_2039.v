(* RRBA7_2039.v — 1 machine-checked BB(7) RRBA proofs (shard 2039) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2039_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RC_1LB1LE_1LC1LG_0LA0RB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
