(* RRBA7_4125.v — 5 machine-checked BB(7) RRBA proofs (shard 4125) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4125_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD1RG_1RE1LD_1LA0LC_0RD0LC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4125_01 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD0RF_1LE---_0LA1LE_1LA0LG_0RB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4125_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RF_1LE---_0LA0LA_1LA1LE_0RB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4125_03 : ~halts (TM_from_str "1RB0LG_0LC---_1RF0LD_1RE0LG_1LF0RF_0RG0LC_0RA1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4125_04 : ~halts (TM_from_str "1RB0LG_0LC---_1RG1LD_1RE0LA_1RA1RF_0LF0RD_1LC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
