(* RRBA7_4081.v — 5 machine-checked BB(7) RRBA proofs (shard 4081) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4081_00 : ~halts (TM_from_str "1RB0RG_1LC---_0LD0LC_1RE1LC_0RF1RA_1LF0RE_0RA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4081_01 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LA_1RA1LE_0LA1LF_0LC1LF_0RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4081_02 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LC_0RE1RE_1LF1RA_1LC1RF_0RE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4081_03 : ~halts (TM_from_str "1RB0RG_1RC1RB_0LD0RA_0LA1LE_0LA0LF_1RA1LE_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4081_04 : ~halts (TM_from_str "1RB0RG_1RC1RB_0LD0RA_0LB1LE_0LA0LF_1RA1LE_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
