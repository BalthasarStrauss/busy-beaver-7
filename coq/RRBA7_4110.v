(* RRBA7_4110.v — 5 machine-checked BB(7) RRBA proofs (shard 4110) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4110_00 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0RG_1LA1RD_---0LC_0RA1RG_0RC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4110_01 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD0RE_1RC1LD_1RF1LC_1RA0RB_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4110_02 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LB0LD_1LE0LG_1RF0LC_1RA0RF_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4110_03 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LA0LD_1LE0LG_0LF1RD_0RB0RD_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4110_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LC1LD_0LD1RE_1LG0RA_0LE---_0LA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
