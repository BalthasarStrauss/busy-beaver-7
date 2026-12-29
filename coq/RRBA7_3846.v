(* RRBA7_3846.v — 5 machine-checked BB(7) RRBA proofs (shard 3846) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3846_00 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA0LE_1LA0RF_1RF1LC_0RC0RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3846_01 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0LD_0RB1RB_1LA0LB_1RF0RG_1RF1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3846_02 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RG_0RB0LB_1LF1RD_1RC0RB_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3846_03 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LD1RE_1LA1RD_0LE0RF_0LA0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3846_04 : ~halts (TM_from_str "1RB0LA_0RC1LE_1RD0RD_1RE0RG_1LF0LA_---1LB_0LB1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
