(* RRBA7_472.v — 14 machine-checked BB(7) RRBA proofs (shard 472) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_472_00 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD1RC_0LE1LF_1RA0RB_1LG1LA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_472_01 : ~halts (TM_from_str "1RB1LC_1LC1RF_0RG0LD_0LE1LE_1LF---_1LA0RG_1RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_472_02 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD1RA_1LF1LE_0RC1RB_0LG0LA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_472_03 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1LE_1RA0RD_0RE0LF_1LG---_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_472_04 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RF1LD_1LA0LF_1RB0LD_0LG0RB_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_472_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LG1LD_0LE---_0RA1LB_1LE1RG_0LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_472_06 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RC_0RD1LB_0LA0LD_0RB0LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_472_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB1RD_0RF---_0LF0LG_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_472_08 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1LC_1RF0LE_---1LF_1RG0RA_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_472_09 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA0LD_0RE1LC_1RE0RA_1LG---_1RG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_472_10 : ~halts (TM_from_str "1RB---_1LC1LE_1LA0LD_1LB1LG_1RB1RF_0LB1RG_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_472_11 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RE_1LE1RC_1LA1LE_---1LC_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_472_12 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE1RG_0RA1LF_1RG0LE_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_472_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RG0LD_1RE0LF_1RA0LF_---1LC_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
