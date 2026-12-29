(* RRBA7_3807.v — 5 machine-checked BB(7) RRBA proofs (shard 3807) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3807_00 : ~halts (TM_from_str "1RB1LC_0RC0RG_0LD0LA_1RE1LF_1RF1RA_1LE0RB_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3807_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD0RF_0LE0RB_1LF1LF_0LB0LA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3807_02 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RF_1LE0LA_1LB1LE_0RD0RC_1LE1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3807_03 : ~halts (TM_from_str "1RB---_1LC1RC_1RD0LC_0RE1RA_0LB1RF_0RG1RF_0RE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3807_04 : ~halts (TM_from_str "1RB0LA_1RC0RC_0RD1RB_1LE0RD_1LF0RB_0LA0LG_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
