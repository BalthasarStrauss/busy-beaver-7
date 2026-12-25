(* RRBA7_040.v — 5 machine-checked BB(7) RRBA proofs (shard 40) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_040_00 : ~halts (TM_from_str "1RB0LB_1RC1RF_1RD1RD_1LE---_0RG1LF_1RA0LE_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_040_01 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1RG_1LE1RF_1LF0LE_0RD0RG_1LA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_040_02 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LG_1LA0RF_0RC1RE_---0RD_1LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_040_03 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LG1LD_1LE1LA_1LA0RF_1LC1RF_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_040_04 : ~halts (TM_from_str "1RB0LC_0LC1RA_0RA1LD_1LE1LF_0LC---_0LG1LA_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
