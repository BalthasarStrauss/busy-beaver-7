(* RRBA7_3360.v — 5 machine-checked BB(7) RRBA proofs (shard 3360) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3360_00 : ~halts (TM_from_str "1RB0RC_0LC---_0RD1RD_1LE0RG_1RD1LF_0RF0LD_1RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3360_01 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0LE_0RG1LC_1LA0LD_1RA0LG_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3360_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RB0LD_1LE1RE_0LC0RE_1RA1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3360_03 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LC_1LE0LG_1RA1LF_0LB---_0LA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3360_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_1LE0LD_0LB0LF_1RB1LG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
