(* RRBA7_3678.v — 5 machine-checked BB(7) RRBA proofs (shard 3678) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3678_00 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1RF_0LE0RA_1LF0LF_1RC0RG_0LE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3678_01 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1LC_1LA0LB_1RE0RF_1RE1RG_0RB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3678_02 : ~halts (TM_from_str "1RB---_1LC1RC_1RD0LC_0RE1RA_0LB1RF_0RG1RF_0RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3678_03 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RA_1RG0LE_1LB0LF_1LD1RF_0LC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3678_04 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RF0LD_1LE0RG_0RB0RD_1LA1RC_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
