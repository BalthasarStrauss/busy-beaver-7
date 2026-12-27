(* IND7_071.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 71) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_071_00 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LD_1LE1LD_0RF1LB_---0RG_1LC1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_01 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LD_1LE1LD_0RF1RB_---0RG_1LC1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_02 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD1LD_0RE0LA_1RA0RA_0RB1RG_---1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_03 : ~halts (TM_from_str "1RB1RF_1RC---_1LC0LD_1LE1LD_0RF1RG_1RF0RA_0LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_04 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_0RF1RE_0RD1RE_1LG0RA_0LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_05 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB---_1LE1LD_0RF1RG_1RF0RA_0LB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_06 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1RB_1LE1LD_0RF1LB_0RA1RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_07 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD1RB_1LF1LE_---1LD_0RG1LB_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_08 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD---_0RE1LG_1RF1RE_1LB0RA_1LD1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_09 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB1RC_---0LE_1LF1LE_0RG0RC_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_10 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0LE_0RE0LC_1LD0RA_1RC0RG_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_11 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0LE_0RE0LC_1LD0RA_1RC0RG_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_12 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0LE_0RE0LC_1LD0RA_1RC1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_13 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0LE_0RE0LC_1LD0RA_1RE0RG_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_14 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0LE_0RE0LC_1LD0RA_1RE0RG_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_15 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0LE_0RE0LC_1LD0RA_1RE1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_16 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD---_1RA0RE_0RA1LC_1RA1LG_0RD0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_17 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RG_1RE1LD_0RC0LF_1RA1LE_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_18 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RD1LB_1LE1RD_---1LF_0RG1LC_0RA0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_19 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RD1LB_1LE1RD_---1LF_0RG1LC_1LA0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_20 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LC1LA_0RF0RE_0RD1RE_1LB---_0LF0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_21 : ~halts (TM_from_str "1RB1RG_0LC1LE_1RD1LB_1LE1RD_---1LF_0RG1LC_0RA0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_22 : ~halts (TM_from_str "1RB1RG_0LC1LE_1RD1LB_1LE1RD_---1LF_0RG1LC_1LA0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_23 : ~halts (TM_from_str "1RB1RG_0LC1RB_1LC1RD_1LE1LD_0RG1RF_1LB0RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_071_24 : ~halts (TM_from_str "1RB1RG_0RC---_0RD1LF_1RE1RD_0LC1LG_1LC1LE_1LF0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
