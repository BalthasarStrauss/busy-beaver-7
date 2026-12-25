(* RRBA7_1801.v — 1 machine-checked BB(7) RRBA proofs (shard 1801) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1801_00 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RF_0LE---_1LB1LE_1LG1RF_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
