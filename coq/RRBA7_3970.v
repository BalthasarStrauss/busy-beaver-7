(* RRBA7_3970.v — 5 machine-checked BB(7) RRBA proofs (shard 3970) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3970_00 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0RG_1LA1LE_---0LC_1LD1RG_0RC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3970_01 : ~halts (TM_from_str "1RB0LB_0RC---_1RD0LF_1RE0RG_1LC1LE_0LA0LD_1RF0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3970_02 : ~halts (TM_from_str "1RB0LB_0RC0LG_0LD0LE_0RE---_1RF1LA_1LB0RG_0LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3970_03 : ~halts (TM_from_str "1RB0LB_1RC0LG_0LD1LB_0RD0RE_1RF---_1LB0RG_0LA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3970_04 : ~halts (TM_from_str "1RB0LC_1LA0LE_1LD1LG_1LA1RB_0LG1RF_1RE0RD_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
