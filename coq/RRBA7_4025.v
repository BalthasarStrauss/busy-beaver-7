(* RRBA7_4025.v — 5 machine-checked BB(7) RRBA proofs (shard 4025) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4025_00 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RA_0LF0LE_1LB1LD_1RG1RF_0RC0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4025_01 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LE_1LE0RE_0LF1RC_1RA1RG_0LC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4025_02 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RG_1LF0LE_1LE1LC_1LA1LB_1RE0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4025_03 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RB_0RF1RD_1LE0RB_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4025_04 : ~halts (TM_from_str "1RB0LB_0LC---_1RE1LD_1LC0LA_1LC0RF_1RG0RF_1RE1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
