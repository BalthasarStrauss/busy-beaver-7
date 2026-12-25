(* RRBA7_349.v — 12 machine-checked BB(7) RRBA proofs (shard 349) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_349_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RA0LD_0LE1LF_0LF---_1LG0LC_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_349_01 : ~halts (TM_from_str "1RB0LD_1LB1RC_0RF0LA_0LE1LC_1RA1RA_0RB0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_349_02 : ~halts (TM_from_str "1RB1RA_1RC1RA_1LD0LF_0RE0LD_1RA0RG_---1LC_0LB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_349_03 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RE1LC_1LD1RF_1LD0RA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_349_04 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1RD_1LE0RC_0LA1LF_1LG0LA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_349_05 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RG_1RE0LF_1RF1RC_1LD0LG_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_349_06 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD1RD_1RB0LE_1LA0LF_1LB0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_349_07 : ~halts (TM_from_str "1RB1LD_0LC0RD_0LD1LC_1LE0RF_1LA0LG_1LD1RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_349_08 : ~halts (TM_from_str "1RB1RB_0RC1LE_0LD0RD_1LB1RD_1LF1LG_1LA---_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_349_09 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LE0RD_1RC1RF_0RF0LB_0LB0RA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_349_10 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RD1LA_1RE0RC_1RB1RA_0LB1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_349_11 : ~halts (TM_from_str "1RB1RF_1LC---_1RA0LD_1LE1LG_1RF0RF_1RC0RB_1RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
