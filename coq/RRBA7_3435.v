(* RRBA7_3435.v — 15 machine-checked BB(7) RRBA proofs (shard 3435) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3435_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_0RB0RE_1LF1RA_---0LG_1RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3435_01 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0RG_1LE0LD_1RE0RF_1LE1RA_0LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3435_02 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD1LD_0RD0RE_1RB0LF_1LE1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3435_03 : ~halts (TM_from_str "1RB0LB_1RC1RF_1RD1LA_1LE0LA_---1LF_0RG0LD_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3435_04 : ~halts (TM_from_str "1RB1RC_0LA1RF_1RD---_1RE0LF_1LF0LB_1RA0LG_0RG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3435_05 : ~halts (TM_from_str "1RB1RF_0RC1RE_0LD1RG_1LB1LF_1LD0LD_1RA1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3435_06 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LC1LD_1LE0LD_0RF1LE_0LD1RA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3435_07 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RF1LD_1LE---_0RA0LB_1LG0RA_1LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3435_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LG0RB_0LA1RC_0LF---_1LB1LC_1LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3435_09 : ~halts (TM_from_str "1RB1RF_1RC1LG_1RD0LD_1RE0LE_1LF1RB_0RA0LB_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3435_10 : ~halts (TM_from_str "1RB1RG_1RC1LG_1LD0LE_---1LC_1RF0LB_1RA1RC_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3435_11 : ~halts (TM_from_str "1RB---_0LC1RD_1LF1LA_1LE0RB_1LC1LD_0LG0LE_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3435_12 : ~halts (TM_from_str "1RB---_1LC0RE_0RA1LD_1RE0LC_1RF1RD_1RA0RG_0LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3435_13 : ~halts (TM_from_str "1RB1LA_0LC1RG_0RE0LD_1LE1LG_0LF1RA_1LC---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3435_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD---_1LE1RD_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
