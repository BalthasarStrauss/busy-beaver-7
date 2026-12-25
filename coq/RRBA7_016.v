(* RRBA7_016.v — 5 machine-checked BB(7) RRBA proofs (shard 16) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_016_00 : ~halts (TM_from_str "1RB---_1LC0RA_0LD0LB_1RE0RE_1RF1RG_1LG0RE_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_016_01 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LB1LD_0LF1RF_1RB0RG_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_016_02 : ~halts (TM_from_str "1RB---_1LC0RD_1LE1RB_0LC0RB_0LF1LA_1LB1LG_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_016_03 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LB0LA_1RG1RF_1LG0RE_0LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_016_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_0RD1LE_1RF0LA_0LG1RB_1LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
