(* RRBA7_2972.v — 5 machine-checked BB(7) RRBA proofs (shard 2972) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2972_00 : ~halts (TM_from_str "1RB1LD_1LC0RC_0RG0RD_---1LE_0LF0LE_0LB1LF_1RG1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2972_01 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD0RG_1LA0LD_1RF0RE_1RG---_1RC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2972_02 : ~halts (TM_from_str "1RB1LF_0LC1RG_0RF0LD_0RE0LB_1LB0RA_1RF1RD_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2972_03 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD0RC_0LA1LE_1LA1LF_1LC0LB_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2972_04 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LD0LC_0LE0LA_1LF0RA_1RB---_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
