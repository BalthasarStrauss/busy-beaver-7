(* RRBA7_3910.v — 5 machine-checked BB(7) RRBA proofs (shard 3910) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3910_00 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0LD_1LC1LE_0RE1LA_0RB0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3910_01 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LC1RD_0RE0LD_1LF0RB_0LA---_1LC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3910_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RA_1RE1LF_1RF---_1LA0LG_0RF1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3910_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LD_1RF1LC_1RG0RF_0RC0LA_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3910_04 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD---_1RE1LF_0RF0LA_1LA0LD_0LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
