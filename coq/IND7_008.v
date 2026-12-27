(* IND7_008.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 8) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_008_00 : ~halts (TM_from_str "1RB0LE_1LC1RB_0LA1LD_0RB1RD_1LF1LE_0RC1LG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_01 : ~halts (TM_from_str "1RB0LE_1RC---_1LC0LD_1LE1LD_0RF1RG_1RF0RA_0LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_02 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB---_1LE1LD_0RF1RG_1RF0RA_0LB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_03 : ~halts (TM_from_str "1RB0LE_1RC0LE_0RD1LC_1LA0RF_---1LB_1RG1RF_1RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LB_1LA1LB_---0LF_1LG1LD_1LG0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_05 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LB_1LA1LB_---0LF_1LG1RA_1LG0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_06 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LB_1LA1LB_---0LF_1LG1RF_1LG0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_07 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LB_1LA1LB_---0LF_1LG1RG_1LG0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_08 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LB_1LA1LB_1LG0LF_1LF1RE_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_09 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD---_1LA1RB_1LF1LE_0RB1RG_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_10 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RG_---0LA_1LF1LD_0RC1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_11 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD1LC_1LE1RD_0RF0LC_1RG0RG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_12 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD1LF_0RF0LA_0LC1LE_---0RG_1LB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_13 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RC1RD_1RE0RB_1LA0RG_---1LA_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_14 : ~halts (TM_from_str "1RB0LF_0LC1LG_1LA0RD_1RE1RD_1RC1LE_---0RB_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_15 : ~halts (TM_from_str "1RB0LF_0LC1LG_1LA0RD_1RE1RD_1RC1LE_---1LA_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_16 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RC_1RE0LB_1LA1RA_0LG1RD_1LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_17 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RC_1RE0RD_1LA1RA_0LG1RD_1LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_18 : ~halts (TM_from_str "1RB0LF_0RC0RB_1RD1RC_1LE---_1LA1RE_0LG1LF_0LB0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_19 : ~halts (TM_from_str "1RB0LF_0RC0RB_1RD1RC_1RE---_1LA1RE_0LG1LF_0LB0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_20 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1LD_1RE0RD_1RC0LB_---0LG_1LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_21 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1LD_1RE0RD_1RC0LD_---0LG_1LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_22 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD---_0LD1LE_1LF1LE_0RG1RA_1RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_23 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1RC_1LE1LB_1LA1RE_0LC1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_008_24 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1RC_1RE1LB_1LA1RE_0LC1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
