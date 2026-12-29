(* RRBA7_4093.v — 5 machine-checked BB(7) RRBA proofs (shard 4093) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4093_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LF1LD_1LA0RC_1LB0RD_1RC1LG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4093_01 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB0RD_0LA0RC_0LE0RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4093_02 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LE0RD_0RB1LA_0LA1LF_0LG1LB_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4093_03 : ~halts (TM_from_str "1RB0LB_1RC0LG_0LD1LB_0RD0RE_1RF---_1LG0RG_0LA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4093_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RC_0LB1LG_0RF---_1RC1RD_0LE0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
