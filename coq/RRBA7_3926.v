(* RRBA7_3926.v — 5 machine-checked BB(7) RRBA proofs (shard 3926) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3926_00 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD0LB_0LE---_1RC0LF_1LE1LB_0RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3926_01 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD0RF_1RA0LE_0LD0LC_0RG---_1LD1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3926_02 : ~halts (TM_from_str "1RB0RB_1LC1RF_0RD0LC_0LB1RE_0RF1LA_1RA1LG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3926_03 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RA1LD_0LE1LF_1LF1LE_0RG0RE_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3926_04 : ~halts (TM_from_str "1RB0RD_0LC0RG_0LA1LD_1LE0LE_1RF1LB_1RC0RA_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
