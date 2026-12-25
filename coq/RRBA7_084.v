(* RRBA7_084.v — 5 machine-checked BB(7) RRBA proofs (shard 84) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_084_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_---1LB_1LF1LF_0LA1LE_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_084_01 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RD_1LE1RG_0RF1LA_1RF0RB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_084_02 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_0LA0RB_0RC1RF_0LF1LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_084_03 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0RB_1RE0RE_1LF0LC_0RF1LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_084_04 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD---_1LE1RB_0LF1LE_1LA0LA_0RB0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
