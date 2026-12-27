(* RRBA7_3365.v — 5 machine-checked BB(7) RRBA proofs (shard 3365) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3365_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LD_1RF---_0RG0RD_1RD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3365_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LF_1LD---_0RG0RD_1RB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3365_02 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RA1LD_1RE---_1RC1LF_0LG0LE_0RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3365_03 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1RE_0LE0LG_0RF0LC_1RB1RF_0LE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3365_04 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1LC_0RE0LG_1RB1RF_0LC1RA_0RF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
