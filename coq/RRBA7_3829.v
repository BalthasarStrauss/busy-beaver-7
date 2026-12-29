(* RRBA7_3829.v — 5 machine-checked BB(7) RRBA proofs (shard 3829) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3829_00 : ~halts (TM_from_str "1RB0LA_1RC0LA_1LD---_1RE0LD_1RF1RA_0RE1LG_1LA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3829_01 : ~halts (TM_from_str "1RB---_1LC0RB_1LF1LD_1LE0RD_1LA1RC_0LC1RG_1RE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3829_02 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD1RC_1RE0LD_0LA0RB_1RE0RG_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3829_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RG1LD_1RB0LD_1RB1RA_---0RB_1LD1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3829_04 : ~halts (TM_from_str "1RB0LA_0RC1LA_0LD1RF_1LE1LC_1LA0RB_0RE0RG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
