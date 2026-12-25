(* RRBA7_030.v — 5 machine-checked BB(7) RRBA proofs (shard 30) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_030_00 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_1LE1LB_0LA1RF_0LG1RC_0LB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_030_01 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RC_1LE0LB_1RF1LF_0LA1RG_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_030_02 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RC_1LE0RE_0LB1RA_0LG0LD_0RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_030_03 : ~halts (TM_from_str "1RB---_1RC1LG_1LD1RC_1RF1LE_1LA0LD_1LB0RF_1LF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_030_04 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0LA1LE_1LB1LF_0LC0LG_0RE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
