(* RRBA7_3644.v — 5 machine-checked BB(7) RRBA proofs (shard 3644) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3644_00 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RF_1LE1RD_1LA1LF_0LD1LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3644_01 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RD_1LE1LA_1LG1LF_1RD---_0RD0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3644_02 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LA0RA_0RG0LE_1LD1LF_1LD1LA_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3644_03 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE1RD_0RA1RC_1LG0LF_0LE1LD_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3644_04 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RB0LD_0RE1LE_1LF0LC_1LB---_0LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
