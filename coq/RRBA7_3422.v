(* RRBA7_3422.v — 5 machine-checked BB(7) RRBA proofs (shard 3422) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3422_00 : ~halts (TM_from_str "1RB1LD_1LB1RC_0RA0RD_1RE0LF_1RF0LB_1LD0RG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3422_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RF_0LD0LE_1LC1LF_0LG0LC_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3422_02 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RA_1LC1LG_0LA0LF_1LD0LG_0LE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3422_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RC_1LE1LB_0LD0LF_1LA0LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3422_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_0LE0LA_1LA0RA_1RB0RA_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
