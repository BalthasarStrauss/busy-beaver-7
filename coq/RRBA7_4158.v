(* RRBA7_4158.v — 5 machine-checked BB(7) RRBA proofs (shard 4158) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4158_00 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RD1LC_1RA0LE_0RD1LE_0RG0LD_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4158_01 : ~halts (TM_from_str "1RB0RB_0RC1RD_0LD1RC_1LE0RG_1LF0LD_0RB0LB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4158_02 : ~halts (TM_from_str "1RB0RB_1LC0RD_1RD0LC_0RE1RA_0LB1RF_1RG---_1LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4158_03 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RF_1LE0RA_1LB0LD_0LA1RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4158_04 : ~halts (TM_from_str "1RB0RC_0RC1LE_0RD1LG_0LE1RC_1LF---_0LA1LB_0LF0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
