(* RRBA7_2350.v — 5 machine-checked BB(7) RRBA proofs (shard 2350) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2350_00 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LB_---0RE_1RG1RF_1RA0RF_1LF1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2350_01 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1LA0LF_0RA1LF_0LA0LG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2350_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RD_0RG0LA_0RF1RC_1LC---_1RE1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2350_03 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LD0LC_1LE0LA_1RA0LG_1RA1RF_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2350_04 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0RA_1LE0LF_1LG1RA_0RA0LC_---1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
