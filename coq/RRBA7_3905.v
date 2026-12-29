(* RRBA7_3905.v — 5 machine-checked BB(7) RRBA proofs (shard 3905) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3905_00 : ~halts (TM_from_str "1RB1RG_0RC0RG_0RD---_0RE1RF_1LF0LD_1LG1RA_1RF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3905_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_0RD0RA_0LE---_1RD1LF_0LA1LA_1LG0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3905_02 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD1RA_0RE0LD_0LC1RF_0RF0LA_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3905_03 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1RA_1LE0LG_0LG0LF_1LE0LE_0RB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3905_04 : ~halts (TM_from_str "1RB---_0RC0LD_0RD1RF_1LE0LA_1LB0LF_0RD0RG_1LD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
