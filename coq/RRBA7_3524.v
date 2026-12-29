(* RRBA7_3524.v — 5 machine-checked BB(7) RRBA proofs (shard 3524) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3524_00 : ~halts (TM_from_str "1RB0RD_0LC0RD_1RD1LC_1RA0LE_---1LF_0LG0LB_1RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3524_01 : ~halts (TM_from_str "1RB0RD_0RC0LE_1RD1RG_1RE0RA_1LF1LE_1LB1RF_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3524_02 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LD1RE_0RA0LA_0RF0RG_1RA0RB_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3524_03 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1RA_1LE0LD_0RB0LC_1RE1RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3524_04 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RG0RF_0LC1RE_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
