(* RRBA7_3457.v — 5 machine-checked BB(7) RRBA proofs (shard 3457) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3457_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE1LA_1RA0LG_0RD---_0LC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3457_01 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD1RB_1RB0LE_1LF0LE_1LG0LB_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3457_02 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LG_1RE0RA_1LB1RC_0RD1LC_1LC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3457_03 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LA0LD_1RE0LG_1RF0RD_0RB1LE_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3457_04 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LG_1LE0LD_1RF1LD_1RA0RF_0RB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
