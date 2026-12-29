(* RRBA7_3877.v — 5 machine-checked BB(7) RRBA proofs (shard 3877) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3877_00 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RF_0LA0RD_1RD0LB_1RB0RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3877_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RD_0LA0RB_0LF1LG_1LA0LD_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3877_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RD_0LA---_1RF0LG_1RB1RE_1LA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3877_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LA0LG_0RD0LF_0RE1RD_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3877_04 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RE1RD_1LF0LE_0LB0RF_1RG---_1LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
