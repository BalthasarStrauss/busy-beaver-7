(* RRBA7_1078.v — 1 machine-checked BB(7) RRBA proofs (shard 1078) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1078_00 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RF_1LE0LE_1LB1LC_1LF1RG_0LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
