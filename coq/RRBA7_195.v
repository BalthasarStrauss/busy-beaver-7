(* RRBA7_195.v — 5 machine-checked BB(7) RRBA proofs (shard 195) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_195_00 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LF1RD_1LG0LA_1LA0LC_1RA1LE_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_195_01 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD---_1RF1LE_0LD1LE_1RG0RG_1LF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_195_02 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RG_0LE0LD_1LA0RF_0LG---_1LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_195_03 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD0RF_1RE1LB_0RA0LD_0LF0RC_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_195_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_1LC1LB_1RA0LD_0RC0RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
