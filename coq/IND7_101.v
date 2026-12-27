(* IND7_101.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 101) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_101_00 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1LC_0LA0RB_1LG0LF_---1LE_1LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_01 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1LC_0LA0RB_1RG0LF_---1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_02 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1LC_0LA0RB_1RG0LF_---1LE_1LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_03 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1RC_0LD1LA_1LF1LE_1LA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_04 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1LC_0LC1RE_1RD1RA_0LG1LA_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_05 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1RA_0LE1RC_1RD1LE_0LG1LA_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_06 : ~halts (TM_from_str "1RB0LF_0LC0LG_1LF0LD_1LE1LD_1LC1RE_0RG1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_07 : ~halts (TM_from_str "1RB0LF_0LC0LG_1RA0LD_1LE1LD_1LC1RE_0RG1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_08 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RD1LC_0LC1RE_1RD1RA_0LG1LA_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_09 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RD1LC_0LC1RE_1RD1RA_0LG1LA_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_10 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_1RE0RC_0LA0LC_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_11 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_1RE0RC_0LA1RE_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_12 : ~halts (TM_from_str "1RB0LF_0LC0RE_---0LD_1LA1LC_1RB0RA_1LG1LD_1LE1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_13 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LD0LD_1LA1RD_0RC1RB_---1LG_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_14 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LD0LD_1LA1RD_0RC1RB_0RG1LF_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_15 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RD1LC_0LC1RE_1RD1RA_0LG1LA_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_16 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RD1LC_0LC1RE_1RD1RA_0LG1LA_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_17 : ~halts (TM_from_str "1RB0LF_0LC0RG_0RD1RC_0LE0LA_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_18 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LA0RB_1RC1RE_---0RD_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_19 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LD_1LE0RC_1LA1LG_---0RA_0LE0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_20 : ~halts (TM_from_str "1RB0LF_0LC1RB_0LF0LD_1LE1LD_1LC1LB_1RF0RG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_21 : ~halts (TM_from_str "1RB0LF_0LC1RB_0LF0LD_1LE1LD_1LC1RB_1RF0RG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_22 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RA0LD_1LE1LD_1LC1RE_0RG1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_23 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RF0LD_1LE1LD_1LC1RE_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_101_24 : ~halts (TM_from_str "1RB0LF_0LC1RE_---0LD_1LA1RD_0RA0RB_1RE1LG_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
