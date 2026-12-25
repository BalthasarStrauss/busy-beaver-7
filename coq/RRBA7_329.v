(* RRBA7_329.v — 15 machine-checked BB(7) RRBA proofs (shard 329) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_329_00 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD0LD_1LE---_1LF0RA_1LG0LC_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_329_01 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RD1LD_0RD0RA_1LA1LG_1RB1RF_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_329_02 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RE_1RE0LG_1RF1RC_1LA1LD_0LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_329_03 : ~halts (TM_from_str "1RB---_1RC0LG_0RD---_0RE1RD_1LF1RD_0LB0LF_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_329_04 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA1RA_1LF0RE_0RB1RE_1LG0LC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_329_05 : ~halts (TM_from_str "1RB1RE_1LB0LC_1LD1LE_1RC1LG_1LC0RF_0LB1RE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_329_06 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_0LE0LF_---0RA_0LA1LA_0RC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_329_07 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LE0RA_0LC0LG_0LF1LF_1RC1LC_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_329_08 : ~halts (TM_from_str "1RB0LF_1LC1LA_1LE0RD_1RE0RD_1RC1RF_0LB1LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_329_09 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_1LB1RE_1LE0RC_1LG---_1LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_329_10 : ~halts (TM_from_str "1RB1LC_1LA1LB_1RC0RD_1RB1RE_0LF0RG_1LC1LE_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_329_11 : ~halts (TM_from_str "1RB1RE_0LC1RG_1RD1RC_0LE0RA_1RA0LF_0RC1LE_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_329_12 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RE0LD_0RA1RF_1RF1RC_0LA0RG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_329_13 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RE_1LC1RG_0RA1LF_1RE0LG_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_329_14 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LD---_1RA0LE_1LA1LF_0RB1LA_0RD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
