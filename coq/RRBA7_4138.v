(* RRBA7_4138.v — 5 machine-checked BB(7) RRBA proofs (shard 4138) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4138_00 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1LD_0LC1LC_1RF1LB_1LD0RG_1RA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4138_01 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD1RE_1LE1LD_1RG1LF_0LA0RB_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4138_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0LD_1RB0RF_0LD1LG_0RE1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4138_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LC_0RE0LG_1RA1RA_---0RG_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4138_04 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RA0LD_1LE---_0LB0LG_1RF0RB_0LC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
