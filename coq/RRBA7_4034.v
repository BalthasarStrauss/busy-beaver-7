(* RRBA7_4034.v — 5 machine-checked BB(7) RRBA proofs (shard 4034) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4034_00 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RA1LD_0LE0RE_1LF1LE_0RG0RE_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4034_01 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RA1LD_0LE1LF_1LF1LE_0RG1RC_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4034_02 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RF1RD_1RE---_1LB1LG_1LF1RG_0RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4034_03 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RD0LC_0RE1RA_0LB1RF_0RB0LC_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4034_04 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RB_1RA1LG_1RF0RA_0LD0RG_0LF1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
