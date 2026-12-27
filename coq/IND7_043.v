(* IND7_043.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 43) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_043_00 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1RA_0LE1LG_0RB0LF_1LD1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_01 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LC1LD_0RA1RE_---0RF_0RG0RF_1LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_02 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LC1LD_0RE1RF_---1RA_0RG0RF_1LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_03 : ~halts (TM_from_str "1RB1RA_0RC1RE_0RD1LC_1LE0RF_0LC0LG_0LA1RA_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_04 : ~halts (TM_from_str "1RB1RA_0RC1RE_0RD1LC_1LE0RF_0LC0LG_0LA1RF_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_05 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LC1LD_0RA1LB_---1RF_0RG0RF_1LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_06 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LD0RD_0LE0LA_0RA1LF_1LE1LG_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_07 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LB1RD_1LE1LF_0RA1LD_1LG0RB_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_08 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LD1RE_1LD1LB_---1LA_0RG0RF_1LG0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_09 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LD1RE_1LD1LB_---1RA_0RG0RF_1LG0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_10 : ~halts (TM_from_str "1RB1RA_0RC1RF_1RD---_1LE1LF_0RA1LD_1LG0RB_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_11 : ~halts (TM_from_str "1RB1RA_0RC1RF_1RD0LD_1LE1LF_0RA1LD_1LG0RB_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_12 : ~halts (TM_from_str "1RB1RA_0RC1RF_1RD0LG_1LE1LF_0RA1LD_1LC0RB_1LE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_13 : ~halts (TM_from_str "1RB1RA_0RC1RF_1RD1RA_1LE1LF_0RC1LD_1LG0RB_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_14 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LC1LD_0RA1RE_0RF0RE_1LF0LC_---1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_15 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LC1LD_0RA1RE_0RF0RE_1LF0LC_---1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_16 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LD_1LE---_0RA1LF_1LE1LG_1LC0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_17 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LD_1LE1LF_0RA1LD_---0RB_1LC0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_18 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LF_1LE---_0RA1LF_1LE1LG_1LC0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_19 : ~halts (TM_from_str "1RB1RA_1LB1LC_0RA1RD_0RE0RD_1LF1RG_0LB---_1LE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_20 : ~halts (TM_from_str "1RB1RA_1LB1RC_1LG1LD_---0LE_0LF1LD_0RG0RA_1RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_21 : ~halts (TM_from_str "1RB1RA_1LC0LA_0LE1RD_0RF0RB_1LD1LE_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_22 : ~halts (TM_from_str "1RB1RA_1LC0LA_0RG0LD_0LE1LD_0RF0RG_0RB---_1RA1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_23 : ~halts (TM_from_str "1RB1RA_1LC0LC_1LD1LC_0RE1RG_---0RF_1RA1RE_1LB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_043_24 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RB1LD_1LE1LG_0RF1LF_---0RA_1RF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
