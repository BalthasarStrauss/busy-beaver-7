(* RRBA7_022.v — 5 machine-checked BB(7) RRBA proofs (shard 22) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_022_00 : ~halts (TM_from_str "1RB---_0RC0LA_1RD1RF_1LE0LG_1LG0LC_1RE0RF_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_022_01 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0RA_1LB1LG_1LF0RE_1RC0LC_0RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_022_02 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RC_1LE1RA_0LB1LF_1RC0LG_1RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_022_03 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1LG_0RE0LF_1LF0LB_0LC0RE_0LD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_022_04 : ~halts (TM_from_str "1RB---_0RC1LE_0RD1RC_1LA0RE_1LF0LB_1LG1LB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
