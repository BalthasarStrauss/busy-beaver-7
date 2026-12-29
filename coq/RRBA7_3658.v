(* RRBA7_3658.v — 5 machine-checked BB(7) RRBA proofs (shard 3658) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3658_00 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RF_1RF1LD_0RB0LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3658_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LA0LG_0RD0RF_1LA0LG_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3658_02 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LA0LD_1LE0RE_1LF0RA_1LA---_1RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3658_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1LE_1RE0LF_1LD1RG_1LC1LB_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3658_04 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_1RE1RG_0LB---_1LB1RE_0RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
