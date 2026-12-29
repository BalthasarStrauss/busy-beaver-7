(* RRBA7_4002.v — 5 machine-checked BB(7) RRBA proofs (shard 4002) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4002_00 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1LE_0LE1LE_0LG0LF_0RA1LA_0LF1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4002_01 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RA_1RE1LG_1LF1RF_1LB0LF_0RC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4002_02 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1LE1RF_0LB0LE_0RG1RC_1LB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4002_03 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_1RG0LE_1LD1LF_0RD0RC_0LE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4002_04 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA1LD_1RE1LG_0RF0LB_1LB0RB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
