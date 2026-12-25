(* RRBA7_2217.v — 5 machine-checked BB(7) RRBA proofs (shard 2217) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2217_00 : ~halts (TM_from_str "1RB0LF_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA1LG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2217_01 : ~halts (TM_from_str "1RB0RG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA---_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2217_02 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LA0RB_---1LE_1RF1LE_1LE1RG_1RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2217_03 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LD0LC_1RE0RA_0RB0RD_0LG0RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2217_04 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_1LF1LE_1LD1LA_1RC0LG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
