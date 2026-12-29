(* RRBA7_4030.v — 5 machine-checked BB(7) RRBA proofs (shard 4030) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4030_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RA_1LB---_1LA1LF_1LG0LA_1RG0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4030_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RA_1LC---_1LA1LF_1LG0LA_1RF0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4030_02 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RG_0LB0LA_0LF1RC_0RC---_0RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4030_03 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RA_0LA1LE_1LF1LD_0LG0RB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4030_04 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_0RE0LD_1RF1RD_0LG1RA_1RA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
