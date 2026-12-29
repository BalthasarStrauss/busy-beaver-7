(* RRBA7_3913.v — 5 machine-checked BB(7) RRBA proofs (shard 3913) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3913_00 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RF_1LE1RA_1LC0LC_0LF0LG_0RD1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3913_01 : ~halts (TM_from_str "1RB0RD_1RC0RG_1RD0RF_0LE0RB_1LF1LF_0LB0LA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3913_02 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE1RD_---0LA_1LB1RF_1LG1RA_1RC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3913_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RD0LC_1LA0RF_0RD0LB_1RG---_0RD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3913_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA1LB_1RD1RG_1LE1RA_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
