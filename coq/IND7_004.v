(* IND7_004.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 4) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_004_00 : ~halts (TM_from_str "1RB0LC_0RC0LF_1RD1RC_1LE0RD_0LB1LD_1LG---_1LG0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_01 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1LA_0RE1LD_1LA0RF_1RG1RF_1RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_02 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1LC_0RE1RG_0RA0RF_1RF1RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_03 : ~halts (TM_from_str "1RB0LC_1LA0LF_1LD1LC_0RE0LG_0RB1RE_1RD1RA_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_04 : ~halts (TM_from_str "1RB0LC_1LA0LG_0RD1RB_1RE1LD_0RB0RF_1RD1RF_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_05 : ~halts (TM_from_str "1RB0LC_1LA0LG_0RD1RB_1RE1LD_1LB0RF_1RD1RF_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1LF_1RC1RD_1RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_0RB0RG_1RF1RE_1RB1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_0RB1LD_1RF1RE_1RB1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_0RB1LD_1RF1RE_1RB1LF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_10 : ~halts (TM_from_str "1RB0LC_1LA1RB_0RD1LC_1RE1LB_---0RF_1RG0RE_0RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_11 : ~halts (TM_from_str "1RB0LC_1LA1RB_0RD1LC_1RE1LB_---0RF_1RG0RE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_12 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_0RE0LG_1RF1RE_1LB0RE_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_13 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_0RE1LG_1RF1RE_1RB0RE_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_14 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_0RE1RB_---0RF_1RG1RE_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_15 : ~halts (TM_from_str "1RB0LC_1LC0LG_0RD1LB_1RE1RD_1RF1RF_1LA1RC_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_16 : ~halts (TM_from_str "1RB0LC_1LC0LG_1LE1RD_1RA0RB_---0LF_1LG1LF_1RB0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_17 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1LC_0RB1LG_1RG1RF_---1RB_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_18 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RA1RD_1LA1LE_---0LD_1RG1RF_1RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_19 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RG1RD_1LA1LE_---0LD_1RG1RF_1RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_20 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LC_0RE1RD_1LG0RF_1RA1RE_0LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_21 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LA_0RG0RE_1RF1LE_1LA0RG_1RE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_22 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LA_1LD1RE_1LB0RF_1RG1RF_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_23 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LC_0RE1RD_1LF0RA_0LA1RG_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_004_24 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD0RG_0LF0LE_---1LD_1RG0RC_1LF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
