(* RRBA7_2932.v — 5 machine-checked BB(7) RRBA proofs (shard 2932) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2932_00 : ~halts (TM_from_str "1RB0RG_0LC0RF_0LD1RD_1LE---_1LB0LF_1LG1LE_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2932_01 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD---_0LG0RE_1LA1RF_0RD0RC_0LB1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2932_02 : ~halts (TM_from_str "1RB0LD_0RC0RA_0RD1LA_1LE---_1LF0LG_0RC0LA_1LF1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2932_03 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RA_1RB0LE_---1LF_1LG0LC_0RC0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2932_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_0LB0LG_1RF0RG_0LC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
