(* RRBA7_4041.v — 5 machine-checked BB(7) RRBA proofs (shard 4041) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4041_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD1RC_1RD0RA_0LC---_0RG1RE_0LA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4041_01 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RE_1LA0LF_0RD0RD_1LD---_1RC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4041_02 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RE_1LA0LF_0RD0RD_1LD---_1RC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4041_03 : ~halts (TM_from_str "1RB1LE_1RC1LC_0LD0LF_1LG1LE_0LC0LA_0LA0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4041_04 : ~halts (TM_from_str "1RB1LG_1LC1RC_1LD0RD_---1LE_0LF1LF_1LA0RA_1RF0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
