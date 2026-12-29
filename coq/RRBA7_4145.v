(* RRBA7_4145.v — 5 machine-checked BB(7) RRBA proofs (shard 4145) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4145_00 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RG_0RE0RG_0LF0LA_1LB1LF_1LF1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4145_01 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RC_0LE0RG_1RA0LF_0LG1LD_0LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4145_02 : ~halts (TM_from_str "1RB---_0RC1RD_0RD0LE_1RE1LG_1LF0RA_0LC1LB_0LE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4145_03 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RF_0LE1LG_1RA0LF_1RC1RB_0LD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4145_04 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE0LG_1LA1LF_1LD0LA_0LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
