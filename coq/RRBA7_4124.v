(* RRBA7_4124.v — 5 machine-checked BB(7) RRBA proofs (shard 4124) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4124_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RE_1LA---_0LF0LC_0RC0RC_1RF0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4124_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LD_1LA---_0LF1LG_1LB0LC_0RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4124_02 : ~halts (TM_from_str "1RB0LE_1LC0LF_1LF0RD_1LA1RD_1LB1RA_0LA0RG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4124_03 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LA_0RE0LC_0LF0RG_1RG---_0RG1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4124_04 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RE0LD_1RC0LA_0RF1RA_1RG0LE_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
