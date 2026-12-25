(* RRBA7_1595.v — 1 machine-checked BB(7) RRBA proofs (shard 1595) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1595_00 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RF_0LA1LE_0LC1LB_0RG1LC_1RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
