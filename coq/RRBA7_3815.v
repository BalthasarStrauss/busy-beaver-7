(* RRBA7_3815.v — 5 machine-checked BB(7) RRBA proofs (shard 3815) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3815_00 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RA_0LE1RC_0RA1LF_0LD0LF_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3815_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_0RD0RA_0LE---_1LF0RD_0LA1LA_1LG0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3815_02 : ~halts (TM_from_str "1RB---_0LC1LD_1LA0LD_1LB0RE_0LC1RF_0RG0RC_1RE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3815_03 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RB_1RF0LE_1LG1LD_1LE0RD_1RB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3815_04 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RA_1RG0LE_1LB0LF_1LD1RC_0LC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
