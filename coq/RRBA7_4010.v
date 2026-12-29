(* RRBA7_4010.v — 5 machine-checked BB(7) RRBA proofs (shard 4010) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4010_00 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LE0RA_1LB1RE_1RA1RF_0RD0LF_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4010_01 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0RB_1RF0LE_1LA1LD_1LE0RD_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4010_02 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LD1LB_1RA1LG_1RF1RA_1RB1LA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4010_03 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RD1LD_1RA0LG_0RC0LF_1LF0LB_---1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4010_04 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD0RA_1LE1LF_0LF1RG_0LA0LD_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
