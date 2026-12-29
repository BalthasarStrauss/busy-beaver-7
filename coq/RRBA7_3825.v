(* RRBA7_3825.v — 5 machine-checked BB(7) RRBA proofs (shard 3825) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3825_00 : ~halts (TM_from_str "1RB---_1RC1RB_0LD0RA_1LE1RD_1RG0LF_1LB0LD_0LC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3825_01 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RB_0LD1RE_0LB---_1LA0RG_0RE0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3825_02 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RG_0RC0RE_1RD1RA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3825_03 : ~halts (TM_from_str "1RB0LB_1RC0RA_1LD1RF_0RF0LE_0LC1LC_0LG1RA_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3825_04 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE0LA_0RF0LD_1LF1LB_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
