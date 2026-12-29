(* RRBA7_3775.v — 5 machine-checked BB(7) RRBA proofs (shard 3775) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3775_00 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LA1LD_0LE0LG_1RC---_1LG1RA_0LA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3775_01 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LE_1RB0LC_1LF1RE_1RE1LD_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3775_02 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD1RF_1RE0RB_0LA0LA_0RD0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3775_03 : ~halts (TM_from_str "1RB1LB_1LA1LC_0LD1RD_1LE0RD_0LF0LE_0RA0LG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3775_04 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LA_1RE0LA_1RG1RF_0LA0RB_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
