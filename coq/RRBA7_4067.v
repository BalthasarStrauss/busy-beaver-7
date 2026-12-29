(* RRBA7_4067.v — 5 machine-checked BB(7) RRBA proofs (shard 4067) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4067_00 : ~halts (TM_from_str "1RB---_0LC0RD_0LD1LC_1RE0LB_1RF1LE_1RG0RF_0RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4067_01 : ~halts (TM_from_str "1RB---_0LC0RE_1RA0LD_1LE1LF_1RF1LF_0RC1RG_0RB1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4067_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LB1RC_1LE1RB_1LG0LF_0LB0RA_1LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4067_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LB1RC_1LE1RB_1LG0LF_0LB0RF_1LF0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4067_04 : ~halts (TM_from_str "1RB---_0RC0LE_1LB1RD_0RE0RG_1LF0LA_1LB0LD_1LE1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
