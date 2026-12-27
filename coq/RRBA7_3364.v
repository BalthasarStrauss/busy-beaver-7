(* RRBA7_3364.v — 5 machine-checked BB(7) RRBA proofs (shard 3364) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3364_00 : ~halts (TM_from_str "1RB1RC_0LA---_0LD0RD_1RF1LE_1LF0LG_0RA1RG_1RC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3364_01 : ~halts (TM_from_str "1RB1RC_0LA0RF_0RD0LE_1LE1RG_0LF---_0RB0LG_1RF0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3364_02 : ~halts (TM_from_str "1RB1RD_1LC---_0RA1LC_1RG0LE_0LF1LE_1RC1LC_1RF0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3364_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF0LD_1LE---_0LB0LG_0LG0RA_0LC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3364_04 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LE0LD_1RD1RE_0LF0LG_0LA0RB_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
