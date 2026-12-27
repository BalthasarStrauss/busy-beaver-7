(* RRBA7_2963.v — 5 machine-checked BB(7) RRBA proofs (shard 2963) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2963_00 : ~halts (TM_from_str "1RB0RC_0LC1LF_0RA1RD_0LE0RG_0RC0LF_1LB1RC_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2963_01 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD1LD_0RE1RG_---1RF_1RA0LB_0LC1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2963_02 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0RF_0LE1LE_1RA0LC_0RC0LF_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2963_03 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD1RF_1RE---_1LB0LF_1RA1LE_0RC0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2963_04 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LD0LC_1RE0RG_1RA1RF_1RD---_1LC1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
