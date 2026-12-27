(* RRBA7_3335.v — 5 machine-checked BB(7) RRBA proofs (shard 3335) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3335_00 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD---_0LE1RG_0LF1RE_0RB1LD_0RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3335_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RA0LD_1LE1LG_0LC0LF_0LC0RG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3335_02 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LA0RD_0RB1RC_1LC0RF_0RG0LC_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3335_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1LA---_0LF1LC_0RA1LG_0RC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3335_04 : ~halts (TM_from_str "1RB1LG_0LC0RA_0LF1LD_1RE0LC_1RB1RE_1RD0LA_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
