(* RRBA7_3354.v — 5 machine-checked BB(7) RRBA proofs (shard 3354) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3354_00 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LE1LD_1LB0LA_1RA1LF_---0LC_0RB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3354_01 : ~halts (TM_from_str "1RB1RA_0LC1RB_0RA1LD_1LE0LF_1RA1LC_0LG1RC_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3354_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RB_1LE0LD_1RF1LD_1RG0RF_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3354_03 : ~halts (TM_from_str "1RB1RC_1RC0RF_0LC0LD_1LE1LD_1LA---_1LF0RG_1RB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3354_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1RG_0LE0LF_0RF---_0LG1LA_0RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
