(* RRBA7_4206.v — 5 machine-checked BB(7) RRBA proofs (shard 4206) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4206_00 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0RD_0LE---_1LG1LF_0RF0LE_1RB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4206_01 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD1RG_0RE0LE_0LF1RF_1RA0LA_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4206_02 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0RE1LC_1LF0LE_0LA0LD_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4206_03 : ~halts (TM_from_str "1RB0LD_0LC0RG_0LA1RD_0RE0LC_1RF0RB_1LD0RF_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4206_04 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0LD_1LE0RF_1LA0LD_0RB1RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
