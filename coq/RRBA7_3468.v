(* RRBA7_3468.v — 5 machine-checked BB(7) RRBA proofs (shard 3468) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3468_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LG1LA_---1RE_0RF0RE_1LG0LC_1LB1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3468_01 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0LC_1LD1RE_---1LF_0RA0RG_0RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3468_02 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LD1RE_1RB0LA_0RF0RG_1RA0RB_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3468_03 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RD1RC_0LE0RF_0LG1LA_1RD1LB_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3468_04 : ~halts (TM_from_str "1RB0LG_0LC---_1LF1RD_0RE1RF_0RF0RC_1LG1RA_1RE1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
