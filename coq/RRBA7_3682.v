(* RRBA7_3682.v — 5 machine-checked BB(7) RRBA proofs (shard 3682) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3682_00 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LC1LA_0RB0RE_1RC1RF_0RG0LC_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3682_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0LB_0LG1LE_0LA1RF_0RB1RE_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3682_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LD_1RF1LC_0RG0RF_0RC0LA_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3682_03 : ~halts (TM_from_str "1RB0LE_1RC1RB_0LD0RF_0LF1RE_1LD1LA_0RB0RG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3682_04 : ~halts (TM_from_str "1RB0LG_0RC1RA_1RD---_1RE1RA_1RF0RD_1LG0LA_0RE0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
