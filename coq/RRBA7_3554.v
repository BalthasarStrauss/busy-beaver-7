(* RRBA7_3554.v — 5 machine-checked BB(7) RRBA proofs (shard 3554) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3554_00 : ~halts (TM_from_str "1RB1RC_1RC0RG_0LC0LD_1LE1LD_1LF0RG_1LA---_1RB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3554_01 : ~halts (TM_from_str "1RB1RD_1RC1RB_0LA0RD_1LE0RF_1LF0LE_1RG0LD_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3554_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_---1RD_0LA1LA_1LA1LG_1RG0RD_1LE0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3554_03 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RA_1LE0LD_1RF0LD_1LG0RA_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3554_04 : ~halts (TM_from_str "1RB1LG_1LC1RD_---1LA_1LF0RE_1LE1RD_1RA0LF_0LA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
