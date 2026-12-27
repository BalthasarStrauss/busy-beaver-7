(* RRBA7_2348.v — 5 machine-checked BB(7) RRBA proofs (shard 2348) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2348_00 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0RA_1RC1LE_0RE1LD_0RC1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2348_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0RE0LG_1RB1RA_1LD---_1LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2348_02 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RF_0RB1LA_1LF1LG_0LD1LB_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2348_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_1RA0LF_0LC1LA_0LG0RA_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2348_04 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_0LE0RC_1RD1LE_0RD0RG_1LD1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
