(* RRBA7_793.v — 5 machine-checked BB(7) RRBA proofs (shard 793) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_793_00 : ~halts (TM_from_str "1RB0LF_1RC1RB_0LC1LD_0RB1LE_0LA0RF_0LD0LG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_793_01 : ~halts (TM_from_str "1RB---_0LC0LE_1LC1LD_1LE0RB_1RF0LA_0RG0RD_0RF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_793_02 : ~halts (TM_from_str "1RB1LC_0RC1RA_0LD1LE_1LB0RA_0RD0LF_---0LG_1LB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_793_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0LF_1LF0LE_1RC1LD_1LA0LG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_793_04 : ~halts (TM_from_str "1RB0LE_0RC0RE_0LD---_1LA1RF_1RF0LD_1RG0LB_1LA1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
