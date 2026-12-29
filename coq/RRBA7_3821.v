(* RRBA7_3821.v — 5 machine-checked BB(7) RRBA proofs (shard 3821) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3821_00 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD1RA_1RE0LD_0RF1RA_0LC1RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3821_01 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RE1LD_1LE0LG_0RA---_1LG1RA_0LA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3821_02 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RG_1LE---_0RB0RE_1LB1LF_0RA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3821_03 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RD1LB_0RE1RF_1LB1RF_1RA0LC_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3821_04 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LD1LC_0RB0LB_1RF---_0RB1LG_1RF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
