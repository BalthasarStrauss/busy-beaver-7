(* RRBA7_4092.v — 5 machine-checked BB(7) RRBA proofs (shard 4092) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4092_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD1RD_1LG---_1LC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4092_01 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA1RA_1LF0RB_1RD1RG_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4092_02 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RB_0LD1RE_0LB---_1LA0RG_0RE0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4092_03 : ~halts (TM_from_str "1RB0LA_1RC0LE_0RD0RG_0LE0RA_1LF0LC_0LA1LB_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4092_04 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LF1LD_1LA0RC_1LB0RD_0LG1LG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
