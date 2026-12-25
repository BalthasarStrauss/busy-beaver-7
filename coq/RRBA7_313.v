(* RRBA7_313.v — 10 machine-checked BB(7) RRBA proofs (shard 313) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_313_00 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD---_0RE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_313_01 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0RF_0LE1RG_1LD1LA_1LF1LA_1LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_313_02 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0LD_1RE0LF_1RA1RA_0LB0RF_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_313_03 : ~halts (TM_from_str "1RB0RD_1LC1RG_---1LD_0LE1RE_1LF0LB_1RB0LD_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_313_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_0RD1LE_1LF1LA_0RA---_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_313_05 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LA1RC_1LG1LE_0RB0LA_0LF0RC_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_313_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RF_1RA0LE_0RA1LD_1RD0LF_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_313_07 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RB0LD_1LE1LB_1RA0LA_0RG---_1LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_313_08 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RE0LD_0LB1LF_0LA1RA_0LB---_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_313_09 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RE0LD_1LE---_1LF1LA_1LA0RA_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
