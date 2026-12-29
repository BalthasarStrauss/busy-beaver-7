(* RRBA7_4101.v — 5 machine-checked BB(7) RRBA proofs (shard 4101) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4101_00 : ~halts (TM_from_str "1RB0RB_1LC1RG_0RD0LC_0LB1RE_0RF1LA_1RA1LD_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4101_01 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0RC_1LE0RA_1RF0LF_1LE1LG_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4101_02 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1RB_1LE0RA_1LB0LD_0LG1LD_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4101_03 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1RG_1LE0RA_1LB0LD_0LA1LD_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4101_04 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1LE_1RE1RG_0LF1LE_1RC1LE_0RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
