(* RRBA7_4047.v — 5 machine-checked BB(7) RRBA proofs (shard 4047) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4047_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LA0LD_0LE1RE_0LF1LC_1RG0RA_1RE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4047_01 : ~halts (TM_from_str "1RB---_1LC1LG_0RD0LB_1RE1RD_0RF0RC_1LF1LC_1RE0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4047_02 : ~halts (TM_from_str "1RB---_1LC1LG_1RF1RD_0RG0LE_0RF1LE_1RA0LB_0RC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4047_03 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RF_1LD0RB_0LF0LB_0LG1LE_0RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4047_04 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RD_0LE1RG_1RB1LE_0RB1LF_1RA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
