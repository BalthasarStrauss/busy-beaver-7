(* RRBA7_029.v — 5 machine-checked BB(7) RRBA proofs (shard 29) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_029_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1LE0LD_1LB1LB_1RA0RC_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_029_01 : ~halts (TM_from_str "1RB---_1RC1LB_0LD1RF_1LD0LE_1LG1LF_1LE0RC_0LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_029_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LE0LD_1RF1LD_0RF0RG_1RA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_029_03 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LA_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_029_04 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LA_1LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
