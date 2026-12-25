(* RRBA7_320.v — 5 machine-checked BB(7) RRBA proofs (shard 320) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_320_00 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0RG_1LG---_1LD1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_320_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1RB1LD_1RA0RB_1RG0RA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_320_02 : ~halts (TM_from_str "1RB1RG_0LC1RA_---1LD_1LE0LD_1LF1RF_0RG0LG_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_320_03 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RF_0RE0LD_1LA1RG_1RA0RC_1LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_320_04 : ~halts (TM_from_str "1RB1LF_1RC1LC_1LD0RC_0LA1LE_1LD0LB_---0LG_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
