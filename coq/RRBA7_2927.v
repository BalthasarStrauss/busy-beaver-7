(* RRBA7_2927.v — 5 machine-checked BB(7) RRBA proofs (shard 2927) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2927_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1RD_1RA1LE_1RG0LF_0LC1LC_0RD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2927_01 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0RB_0RC0LE_0LF1LD_1LA0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2927_02 : ~halts (TM_from_str "1RB0LE_0RC0RB_0LD1RF_1LE1RE_1RD0LA_0RB1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2927_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE---_0LB0LF_0LG0RF_1LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2927_04 : ~halts (TM_from_str "1RB1LC_1RC1RB_1RD0RA_0LE0RG_1RA1LF_0LA0LE_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
