(* RRBA7_4083.v — 5 machine-checked BB(7) RRBA proofs (shard 4083) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4083_00 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD0LE_1RE---_1LF0RA_1LG1LB_0RE1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4083_01 : ~halts (TM_from_str "1RB1LD_1LC0RF_---0RA_0LE1LG_1LA0LE_1RB0RD_1RG1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4083_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LF_0LB1LD_0LA1RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4083_03 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1LF_1RG0RA_1LA1LB_0RG0LE_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4083_04 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1RC1RD_1LG1LA_1LC0LB_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
