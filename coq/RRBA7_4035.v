(* RRBA7_4035.v — 5 machine-checked BB(7) RRBA proofs (shard 4035) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4035_00 : ~halts (TM_from_str "1RB0RE_0RC0RB_0LD1RG_1RE0LE_0RF0LC_1LC1RB_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4035_01 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0LF_1RA1RB_1RC---_1RG0LA_1LG0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4035_02 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE0RD_---1LB_1LB1RF_1LG1RA_1RC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4035_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA1LB_1RD0LC_1RG1RA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4035_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA1LB_1RD1RF_1RG1RA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
