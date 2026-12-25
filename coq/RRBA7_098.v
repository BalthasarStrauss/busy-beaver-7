(* RRBA7_098.v — 5 machine-checked BB(7) RRBA proofs (shard 98) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_098_00 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RC_1RE1LE_0LA1LA_0RB1LE_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_098_01 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1RF_1LE---_0RC1LA_0RG1LE_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_098_02 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA1LD_1LA1RA_1RC1RF_1RE---_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_098_03 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RF_1LE0RA_0RC1LD_1RC0LD_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_098_04 : ~halts (TM_from_str "1RB0LG_0RC0LA_0RD0LB_1LE1RF_1LF0LA_1RC1LE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
