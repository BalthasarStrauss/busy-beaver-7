(* IND7_006.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 6) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_006_00 : ~halts (TM_from_str "1RB0LD_1LC1LE_0RD1LB_1LC1RD_1LA0RF_0RG1RE_1RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_01 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LD_1LC1LE_1LA0RF_0RG1RE_1RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_02 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1LC_---0LC_0RB0LF_0RF1RG_1RA0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_03 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RE_---0LE_1RF1LA_1RA1RE_0RB1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_04 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD---_0RE1LG_1RF1RE_1LB0RA_1LD1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_05 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA1RE_0LG1RB_1LF1LE_0RB1RF_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0LG_1LE1LD_0RB1RF_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD1RC_1LE1LD_0RB1RF_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD1RC_1LE1LD_0RF0LA_---0RB_0LA1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD1RC_1LE1LD_0RF0LA_---0RB_1LB1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RG_---0LE_1LF1LA_0RC1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_11 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RG_---1LE_1LF0LD_0RC0RD_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_12 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RG_---1LE_1LF0LD_0RC1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RG_---1LE_1RF0LD_0RC1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_14 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RF_---1LA_0RC1LE_1RG1RF_1RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_15 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1RC_---0LE_1LF1LE_0RG0RC_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_16 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD1LC_1LE0RB_---1LF_1LG0RA_0RD0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_17 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD1LC_1LE0RB_---1LF_1LG0RA_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_18 : ~halts (TM_from_str "1RB0LE_0LC0LA_0RA0RD_1RE1RD_1LF1LG_---0LB_1RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_19 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LC_1LA0RG_0LF1LA_0RA0RC_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_20 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LC_1LA0RG_0LF1LA_0RG0RC_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_21 : ~halts (TM_from_str "1RB0LE_0RC0LC_0RD1LF_1RE0LD_1RF1RC_1LB0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_22 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0LA_1LA1RD_0LF1RB_0LB1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_23 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LD1LE_0RA0LD_1RG1RF_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_006_24 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD0RF_0LE0LE_---1LA_1RG1RF_1RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
