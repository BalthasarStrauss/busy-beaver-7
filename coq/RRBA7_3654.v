(* RRBA7_3654.v — 5 machine-checked BB(7) RRBA proofs (shard 3654) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3654_00 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LC_0RE1LF_1RG1RB_0LC1LA_0RF0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3654_01 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0RA_1LA0LF_1LD0LG_0LA1RB_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3654_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RF_1RF0LC_0RB0LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3654_03 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0RF_0RD0LE_1LA1LD_0LE---_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3654_04 : ~halts (TM_from_str "1RB1RD_0LC1RA_1LD0RB_0RB1LE_0LD1LF_0LG1RC_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
