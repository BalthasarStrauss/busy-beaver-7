(* RRBA7_3356.v — 5 machine-checked BB(7) RRBA proofs (shard 3356) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3356_00 : ~halts (TM_from_str "1RB---_0RC1LE_0LD0RE_1RC1LD_1RF1LC_1LE0RG_0RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3356_01 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1RC0LG_0RE0RF_1RA1RF_1LC0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3356_02 : ~halts (TM_from_str "1RB---_1LC0RG_0LE0LD_1RE1LB_0RF0LF_0LA0RB_0LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3356_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_0LE0LG_1LF0RF_1RB1LA_1RB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3356_04 : ~halts (TM_from_str "1RB---_1LC1LD_0LE0RD_1RF1LC_1RC1LE_1LD0RG_0RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
