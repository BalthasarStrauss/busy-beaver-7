(* RRBA7_838.v — 5 machine-checked BB(7) RRBA proofs (shard 838) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_838_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD0LC_0LE0LB_0RF1RA_1RG0RA_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_838_01 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1RB_0LE---_1RA1LF_0LG0RA_1LC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_838_02 : ~halts (TM_from_str "1RB1LF_1RC0LD_0LC1RD_1LE0RA_1LG0LA_0RB0RE_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_838_03 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LD_1LC0RE_---1RF_0RB0LC_1RF1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_838_04 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LG0RD_1RA1RE_0LF0RA_0LC1LE_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
