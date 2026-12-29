(* RRBA7_3804.v — 5 machine-checked BB(7) RRBA proofs (shard 3804) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3804_00 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RF_1LE1RA_1LC0LF_0LF0LG_0RD1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3804_01 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1LC_1RE0LB_0RB1LF_1RE1RA_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3804_02 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RE_1RA0LE_0LA0LF_0RD0LE_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3804_03 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RD_0LA1RF_0RB1LE_1RG0LB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3804_04 : ~halts (TM_from_str "1RB1LC_1RC1RB_0LD1RF_1RA1LE_0LA0RA_0LE1RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
