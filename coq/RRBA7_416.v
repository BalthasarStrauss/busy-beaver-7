(* RRBA7_416.v — 21 machine-checked BB(7) RRBA proofs (shard 416) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_416_00 : ~halts (TM_from_str "1RB---_1LC0LG_0RD1LB_0RF0RE_0LC1LE_0RA1RF_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_01 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RA1LD_0LE0LG_0LF0LC_1RC1LC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LG1LE_1LB0LA_1RA0RE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_03 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD0LC_0RB1LF_0LE0RA_1RC1LG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_04 : ~halts (TM_from_str "1RB---_1LC0LE_1RD1LD_1LB0RB_0RA1RF_0RG0LB_0LB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_05 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LE1RD_1RE0RB_0LC1LA_---1LG_1RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_06 : ~halts (TM_from_str "1RB1RF_1LC1LE_---0LD_1RA0LG_0RA1LB_0RD0RA_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_07 : ~halts (TM_from_str "1RB---_0RC1LF_1LB0RD_0RE1RD_1LC1LF_1LE1LG_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_08 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_0LF0LE_1LC0LD_0RB1LD_0RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_09 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LG1LD_1LA0RE_1LC1RD_0LG---_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_10 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LB0RD_1RE1LA_1LD1RB_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_11 : ~halts (TM_from_str "1RB0LF_1RC0RC_0LD1LE_0RF0LE_1LD0RB_1RE1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_12 : ~halts (TM_from_str "1RB1RA_1LC0RF_---1LD_1LE1LF_1RE0RA_0RE1LG_1LC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_13 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RF_1LC0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_14 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RF_0LE1RE_0RA1LF_1RC0LG_0RE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_15 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RD0LD_0RE1LA_1RA0LC_1RB1RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_16 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LC_0RE1LF_0RA1RE_---1LG_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_17 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0LF_0RE1LB_1LF1RE_0LG1LC_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_18 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0RF0RE_0LF0RB_1RE1LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_19 : ~halts (TM_from_str "1RB---_0LC1RE_1LG1LD_1RB1LF_1LF0RB_1LC1LE_1RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_416_20 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0LF_0RG1LE_1RF0LD_1RA1RE_1RG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
