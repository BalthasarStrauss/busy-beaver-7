(* RRBA7_4091.v — 5 machine-checked BB(7) RRBA proofs (shard 4091) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4091_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LG_1RA0LB_0RG0RE_0LE0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4091_01 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1RE1LG_1RF0RA_1RB0RE_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4091_02 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1LF_1LE1RG_0LG0LC_0LG1RE_1RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4091_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RD_1LA0LE_0RB0LF_0LB0RC_1LF1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4091_04 : ~halts (TM_from_str "1RB0LA_0RC1LC_0LD1RE_1LA1RA_0RF1RG_1LG0RB_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
