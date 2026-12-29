(* RRBA7_3871.v — 5 machine-checked BB(7) RRBA proofs (shard 3871) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3871_00 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0RG_1LE1LG_---0LF_1LG1LA_1RC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3871_01 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD0RD_1RE1RA_0LF0RG_---1LB_0LA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3871_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0RB_1LF1RE_0RD---_0LG0LA_1RA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3871_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_1RF1LE_1LC0LD_0LF0RG_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3871_04 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RD0LB_0RC1RE_1RA0RF_1RG---_1RB1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
