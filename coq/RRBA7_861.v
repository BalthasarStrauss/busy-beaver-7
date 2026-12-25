(* RRBA7_861.v — 5 machine-checked BB(7) RRBA proofs (shard 861) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_861_00 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LB1RD_1RE0RC_1LA1RF_0LF0RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_861_01 : ~halts (TM_from_str "1RB1LA_0RC1RF_0RD---_1LE0RB_0LE1LA_0RG1RD_0LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_861_02 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RD0RB_1RA0RF_0RG1RE_0RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_861_03 : ~halts (TM_from_str "1RB0RE_1RC---_1LC1RD_1RG1RE_1LF1RA_0LG0LF_1RD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_861_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LG0LA_1RG0RF_0LA---_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
