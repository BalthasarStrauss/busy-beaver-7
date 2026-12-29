(* RRBA7_3907.v — 5 machine-checked BB(7) RRBA proofs (shard 3907) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3907_00 : ~halts (TM_from_str "1RB---_1LC1RE_1LF0LD_1LA0RF_1LD1RA_0LE1RG_0RB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3907_01 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0LE_1LE1RG_0LF0RC_1RC0LC_0RE1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3907_02 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1RE_1RF0LC_0LD1RA_0RG0RF_1LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3907_03 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RC_0RB1RE_0RG1LF_0LE0LF_1RD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3907_04 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RB_1LE0LF_0RC0LD_1RG0LE_0RA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
