(* RRBA7_3934.v — 5 machine-checked BB(7) RRBA proofs (shard 3934) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3934_00 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LD1LB_1RE0LC_0LF0RA_0LG1LE_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3934_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RC0LD_1LE1LF_0RD1LG_1RB---_1LC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3934_02 : ~halts (TM_from_str "1RB1RF_0LC0RA_---1LD_1LE0LA_1RA1LC_0RG1RA_1LD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3934_03 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1RA_0LD1LE_0LA0LE_1RG---_0LC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3934_04 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RD0LB_0RC1RE_1RF0RG_1RB0RA_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
