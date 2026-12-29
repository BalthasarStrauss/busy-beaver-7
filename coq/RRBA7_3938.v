(* RRBA7_3938.v — 5 machine-checked BB(7) RRBA proofs (shard 3938) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3938_00 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1RF_1RF0RG_1RC0LE_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3938_01 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD0LA_1RD1RG_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3938_02 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RE0RD_0RB1LC_1RG0LF_1RC1LA_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3938_03 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LG1LD_1LA0RC_1LB1LF_0RG---_0RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3938_04 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0LA_0RE1LE_0RF0RD_1LF1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
