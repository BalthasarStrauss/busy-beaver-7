(* IND7_005.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 5) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_005_00 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD0RG_1LF0LE_---1LD_0RC1RA_0LF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_01 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD0RG_1LF1LE_---0RA_0RC1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_02 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD0RG_1RF1LE_---0RA_0RC1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_03 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD1RG_1LF0LE_---1LD_0RC0RG_1RA0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_04 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD1RG_1LF1LE_---0RA_0RC0RG_1RA0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_05 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD1LC_0RF1RE_1LA1RE_---0RG_1RB1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LC_0RE1RD_1LF0RG_0LA0RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LC_0RE1RD_1LF0RG_0LA0RG_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_08 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LC_0RE1RD_1LF0RG_0LA1LB_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_09 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LG_1LD1LE_0RF0RE_1LA1RB_0LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_10 : ~halts (TM_from_str "1RB0LD_0LC1LG_0RE0RD_1LB0RF_1RD1LE_1RE1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_11 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LC0LA_---1RE_1RA0RD_1LG1LF_0RE0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_12 : ~halts (TM_from_str "1RB0LD_0RC0RG_0RD1RC_1LE1LD_1RF1RB_1LA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_13 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD0RE_0LB1LG_1RF1RE_1RB1LG_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_14 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD0RF_0LE1RD_---1LA_1RG1RF_1RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_15 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0LA_1LE1LD_0RG0LF_0LD0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_16 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RB_1LE1LD_1RF0LG_1LF0RB_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_17 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RB_1LE1LD_1RF1LG_1LF0RB_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_18 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RB_1LE1LD_1RF1LG_1RE0RB_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_19 : ~halts (TM_from_str "1RB0LD_0RC1RD_1RD---_1RE0LF_1LA0RG_0LG0RA_0LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_20 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD---_1LE1LG_0RF1LD_1RB1RF_1LA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_21 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD0LA_1LE1LD_0RG1RF_1LA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_22 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RD1LC_1LG0RE_1RF1RE_1RD1LF_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_23 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LB1LA_1LE1RD_1LG0RF_1RC0RE_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_005_24 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RD1RC_1LE1LD_0RB1RF_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
