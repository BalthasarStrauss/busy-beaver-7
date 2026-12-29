(* RRBA7_3758.v — 5 machine-checked BB(7) RRBA proofs (shard 3758) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3758_00 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0RF_1LE0LD_0LB1LB_1RB1RG_0RG0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3758_01 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RD1LB_0RA0RE_1RA1RF_1RG0LB_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3758_02 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LA_1RE0LA_1RC1RF_0RG0RB_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3758_03 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1RB0LG_0RD1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3758_04 : ~halts (TM_from_str "1RB1RC_0RC0RC_1LD0RA_0LA1LE_1LF1LG_1LC1RD_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
