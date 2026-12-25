(* RRBA7_1142.v — 5 machine-checked BB(7) RRBA proofs (shard 1142) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1142_00 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_0LC0LA_0RF1RG_---0RB_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1142_01 : ~halts (TM_from_str "1RB0RD_0RC1RC_1LD0RB_0LD1LE_1LA1LF_0RG---_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1142_02 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RC_1LF1LE_0LB0LD_1RB0LG_0RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1142_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RE1RF_1LB0RG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1142_04 : ~halts (TM_from_str "1RB0RF_0RC1LE_0RD1RC_1LE1RA_1LB1LF_1RG0LB_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
