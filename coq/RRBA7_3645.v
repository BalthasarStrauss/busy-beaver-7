(* RRBA7_3645.v — 5 machine-checked BB(7) RRBA proofs (shard 3645) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3645_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_1LG---_0LB1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3645_01 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0LG_1LF1LE_1RG0LD_1LA0RB_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3645_02 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RA0RE_0RG1RF_1RC1LB_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3645_03 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RD0LB_1RA0RE_0RF---_0LG0RC_1RC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_3645_04 : ~halts (TM_from_str "1RB0LC_1LC0RB_1LF0LD_1RE1LC_0RD---_1RG1LA_1LD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
