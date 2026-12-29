(* RRBA7_3750.v — 5 machine-checked BB(7) RRBA proofs (shard 3750) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3750_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LC_1RE0LC_0LA---_1RG0RB_1LD1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3750_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RF_1LE1RE_1RD0LA_0RG---_1LA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3750_02 : ~halts (TM_from_str "1RB0LA_1RC0LA_1LD---_1RE0LD_1RF1RA_0RE1RG_1LB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3750_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LB1RA_0LE0LD_0RG0LF_1LE0LB_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3750_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LD0RF_1RD1LE_1LA0LD_0RB0RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
