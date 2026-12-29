(* RRBA7_4204.v — 5 machine-checked BB(7) RRBA proofs (shard 4204) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4204_00 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RF1LD_1LA0LA_0RB0RF_1RG---_1LD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4204_01 : ~halts (TM_from_str "1RB0LA_0RC0RB_1RD0LF_1LE1RB_0LA1LE_1RG1RA_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4204_02 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD0RB_1LE0RF_0RF0LA_0RG0LD_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4204_03 : ~halts (TM_from_str "1RB0LA_1RC1LF_0LD---_1RF0RE_1LA1RG_1RE1LF_0RB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4204_04 : ~halts (TM_from_str "1RB0LA_1RC1RB_0RD1LD_1LE1RG_0LF---_1RA1LA_0RD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
