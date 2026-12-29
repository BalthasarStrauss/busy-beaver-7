(* RRBA7_4187.v — 5 machine-checked BB(7) RRBA proofs (shard 4187) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4187_00 : ~halts (TM_from_str "1RB0RF_1RC0LA_0LD1RG_1LF1RE_1LB0RD_0LE---_1RE1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4187_01 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD1RA_0RC0LE_1LD1LC_1RB---_0RB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4187_02 : ~halts (TM_from_str "1RB0RG_0RC---_0LD0RD_1RE0LG_0RF0LC_1LC1RA_1RB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4187_03 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD0RE_1RC1LD_1RF1LC_1RA0RB_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4187_04 : ~halts (TM_from_str "1RB0RG_0RC1LA_0LD0LA_1RE0LF_1RF0RA_1LD1RC_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
