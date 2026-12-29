(* RRBA7_4061.v — 5 machine-checked BB(7) RRBA proofs (shard 4061) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4061_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RG_0LA---_0LF0LG_1LA0LD_0RC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4061_01 : ~halts (TM_from_str "1RB1LE_1LC1RE_1RD0LC_0LB1RF_0RD0RG_1RA---_0LF0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4061_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RE_1LD0RA_0RF0RF_1LA0LG_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4061_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LA0LF_0RD0RD_1LG---_1LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4061_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RG_1RE1LD_0LD0RA_0RE1RC_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
