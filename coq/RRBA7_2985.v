(* RRBA7_2985.v — 5 machine-checked BB(7) RRBA proofs (shard 2985) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2985_00 : ~halts (TM_from_str "1RB0RG_0LC0RD_0LF1LD_0LE1RA_1LB0LB_1LA1LA_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2985_01 : ~halts (TM_from_str "1RB1LA_1LB0RC_0LG1LD_0LE---_1LF1RG_1RG0LC_0RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2985_02 : ~halts (TM_from_str "1RB1LA_1LC1LG_1LA0RD_1RC0RE_1LF1RD_0LA1LB_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2985_03 : ~halts (TM_from_str "1RB1LD_1LC1LF_0RD0LB_1LG1RE_1RB0RB_0LA1RF_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2985_04 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0LE_1RF1LC_0RF0RB_1RA1RE_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
