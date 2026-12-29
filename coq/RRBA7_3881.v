(* RRBA7_3881.v — 5 machine-checked BB(7) RRBA proofs (shard 3881) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3881_00 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RB_1RA0LE_1LF0RB_1LB0LD_0LC0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3881_01 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RA_1RG0LE_1LB0LF_0RG1RF_0LC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3881_02 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD0RB_0LD1RE_1LA0RF_0RG0LE_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3881_03 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1LB_0RF---_1LE0RB_1RD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3881_04 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RF0LD_1RE0RG_0RB0RD_1LA1RC_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
