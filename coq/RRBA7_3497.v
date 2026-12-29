(* RRBA7_3497.v — 5 machine-checked BB(7) RRBA proofs (shard 3497) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3497_00 : ~halts (TM_from_str "1RB---_0RC1LD_0LD1RF_1RE0LF_0LB1RB_0RG0RA_1LC0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3497_01 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LB1RD_1RE1RE_1RC0RB_---1LG_0LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3497_02 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LF_1RA1LE_1LG0LD_0RF1RB_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3497_03 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RD0LB_1LA0RE_1RF0RF_1RD1LD_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3497_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD1RG_1LE---_0LA0LF_0RB0LC_1LG1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
