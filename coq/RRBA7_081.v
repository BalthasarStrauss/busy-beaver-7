(* RRBA7_081.v — 5 machine-checked BB(7) RRBA proofs (shard 81) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_081_00 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RD0LD_0RE0LC_1RA0LF_1RE1LA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_081_01 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LE_0LE0RG_0LA1LF_1LE1RD_1RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_081_02 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1LE1RB_0LA1LF_1LG0RG_0RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_081_03 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB1RE_0LF1LC_1LD0RC_---0LG_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_081_04 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD0LG_1LD0RA_1LA1LF_1LC0RB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
