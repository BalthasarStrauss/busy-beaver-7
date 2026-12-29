(* RRBA7_4029.v — 5 machine-checked BB(7) RRBA proofs (shard 4029) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4029_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LD0RF_1RC1LE_1LA0LD_0RB1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4029_01 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD0RG_1LE1RA_1RF1LD_1LE0RB_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4029_02 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RE_1RC1LD_1RF1LC_1RA0RG_0RC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4029_03 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RA_1RE1LE_1LG0LF_---1LA_0LB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4029_04 : ~halts (TM_from_str "1RB0LE_1RC0LA_0LD1RF_1LB0RE_1LC1RD_1RD1RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
