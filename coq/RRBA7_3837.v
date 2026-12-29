(* RRBA7_3837.v — 5 machine-checked BB(7) RRBA proofs (shard 3837) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3837_00 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1LA_1LE---_1LF1LE_1RF0LC_0RB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3837_01 : ~halts (TM_from_str "1RB0RG_1RC0RF_0RD0RA_0LE---_1LF1LF_0LA1LA_1LD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3837_02 : ~halts (TM_from_str "1RB1LC_1RC1RD_0LB0RG_1LE---_0LA0LF_1RG1LE_0RE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3837_03 : ~halts (TM_from_str "1RB---_1RC1RB_0RD0RB_0LE1RD_0LF1LF_1LA0LG_1LC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3837_04 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LC_1RA0RF_---1RD_1LG0LF_1LB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
