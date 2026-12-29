(* RRBA7_4183.v — 5 machine-checked BB(7) RRBA proofs (shard 4183) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4183_00 : ~halts (TM_from_str "1RB0RA_1RC1RE_1RD0RF_1RE0LD_0LF0RG_---1LG_1RA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4183_01 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF---_1LB0LE_0LE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4183_02 : ~halts (TM_from_str "1RB0RC_0LC0RF_0LA0RD_1RE---_1LF0RA_1LG0LE_0LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4183_03 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LG0LD_1RE0LE_1LD1LF_---1LC_1RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4183_04 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1RB1RE_0RF---_1RG0LA_1RA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
