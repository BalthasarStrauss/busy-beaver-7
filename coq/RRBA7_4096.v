(* RRBA7_4096.v — 5 machine-checked BB(7) RRBA proofs (shard 4096) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4096_00 : ~halts (TM_from_str "1RB0LD_1RC1LG_1RD0RC_1LE0RG_1LB1RF_---1LB_0RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4096_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RC_---1LE_1LC1RA_1RB1RG_0LC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4096_02 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LC_1LA0RG_1LF---_1LD0LG_0LA1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4096_03 : ~halts (TM_from_str "1RB0LE_0LC1RF_0RF1RD_1LA---_1LB0RB_1RG1LA_0RE0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4096_04 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0RA_1LA0LF_1LD0LG_0LA0RF_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
