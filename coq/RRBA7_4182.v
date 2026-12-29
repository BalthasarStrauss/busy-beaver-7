(* RRBA7_4182.v — 5 machine-checked BB(7) RRBA proofs (shard 4182) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4182_00 : ~halts (TM_from_str "1RB0LF_1RC0RD_0RD0RA_1LE0LA_0LA1LG_1LE0RC_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4182_01 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD0RA_1RD1LE_---1LF_0LA0LC_0LA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4182_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RG0LD_1LA1RD_1RF---_1RA0RG_0RB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4182_03 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0LE_1RA0LE_1LC1LF_1LD---_0RC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4182_04 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0RF_1RA0LE_0LD0LC_0RG---_1LD1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
