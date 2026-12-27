(* RRBA7_2980.v — 5 machine-checked BB(7) RRBA proofs (shard 2980) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2980_00 : ~halts (TM_from_str "1RB---_0LC1RF_1RE0LD_0LB0RG_1RF1LD_0RG1RA_1LB0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2980_01 : ~halts (TM_from_str "1RB---_0RC1RF_1LB1RD_1RE0RB_1LE0RB_1LG0LA_0LB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2980_02 : ~halts (TM_from_str "1RB---_1LB1RC_1LA1RD_1LE0RG_0RD1RF_0LF1LC_1LF0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2980_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LG_1LF0RF_1RB0RG_1RB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2980_04 : ~halts (TM_from_str "1RB---_1RC0RB_0LC0LD_1LE1LD_1LF0RE_1LG0LA_1RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
