(* RRBA7_3700.v — 5 machine-checked BB(7) RRBA proofs (shard 3700) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3700_00 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LA0LD_0RE1LD_0RF0LC_1LB0RB_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3700_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RE0RD_0RB0LD_1RG0LF_1RC1LA_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3700_02 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD0RD_1LE0RE_0LF1RC_1RA0LE_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3700_03 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LA0LD_1LC1LE_1LF0RB_0LG1LE_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3700_04 : ~halts (TM_from_str "1RB1LC_0RC1LE_1RD0LA_1LB0RF_1LC1LG_1LD0RA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
