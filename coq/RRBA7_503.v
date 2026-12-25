(* RRBA7_503.v — 5 machine-checked BB(7) RRBA proofs (shard 503) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_503_00 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LG_1LE0RE_1LA1RE_1LC0LA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_503_01 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RF_1LE0LD_1LB1LB_1RA0RC_1RG1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_503_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LG0RE_1LA1LF_0LA---_1LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_503_03 : ~halts (TM_from_str "1RB0RA_0LB0LC_1LD1LC_1LE0RG_1LF0LF_1RA1RG_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_503_04 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD0LB_1LE1LC_0RF0RG_0LE0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
