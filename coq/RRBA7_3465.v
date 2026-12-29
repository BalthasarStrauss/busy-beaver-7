(* RRBA7_3465.v — 5 machine-checked BB(7) RRBA proofs (shard 3465) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3465_00 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_1LC1RE_0RB0RG_1LA1RF_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3465_01 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD0LF_0LE1LD_1RA0RB_1LC---_0LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3465_02 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_0LG1RE_0RF0LD_1LD1RA_1RC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3465_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1LF1LE_0RG0RD_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3465_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD1RF_1LE1LD_1LF---_1LB0RF_0LG1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
