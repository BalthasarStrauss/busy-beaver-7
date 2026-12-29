(* RRBA7_3659.v — 5 machine-checked BB(7) RRBA proofs (shard 3659) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3659_00 : ~halts (TM_from_str "1RB0RD_1LC0RB_0RF1LD_1LE0LA_1LB---_1RA1LG_0LF0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3659_01 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LD1LB_1RA1LG_1RF1RA_0LE1LA_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3659_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LB1RC_1LE1RB_1LG0LF_0LB0RA_1LF0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3659_03 : ~halts (TM_from_str "1RB---_1LC0LE_0RF0LD_1RA0RE_1RE1LB_1RG1RF_1RD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3659_04 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD0RB_1LF0LE_0LD1LC_1RG---_0RA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
