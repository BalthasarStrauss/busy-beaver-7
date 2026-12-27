(* RRBA7_2992.v — 5 machine-checked BB(7) RRBA proofs (shard 2992) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2992_00 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD0LD_1RF1LE_0LD0LE_0RB1LG_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2992_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0LE0LG_1LF0RG_1RA---_1RB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2992_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RG_1RF1RC_1LE---_0RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2992_03 : ~halts (TM_from_str "1RB1LB_0LC0RC_0RG1RD_1LE1RF_1RE0LD_0RA---_0LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2992_04 : ~halts (TM_from_str "1RB1LC_1LC0RA_0LD1RC_1LE1LD_0RB0RF_---1RG_0RF1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
