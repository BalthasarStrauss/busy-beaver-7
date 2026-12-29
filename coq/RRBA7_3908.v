(* RRBA7_3908.v — 5 machine-checked BB(7) RRBA proofs (shard 3908) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3908_00 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1RF_1LC---_1RC0LG_0RD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3908_01 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LE1RD_0RC0RD_1LA0RF_1RG1RA_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3908_02 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RF_1LE1RA_1RD0LA_0RG---_0RC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3908_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LC1LA_1RE1RD_0RB0RF_---1RG_0RC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3908_04 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RD0LC_0RE1RC_0LB1RA_0LF0RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
