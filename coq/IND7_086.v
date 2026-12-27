(* IND7_086.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 86) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_086_00 : ~halts (TM_from_str "1RB---_0LC0LF_1RF0LD_1LE1LD_1LC1RE_1RA0RG_0LF1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_01 : ~halts (TM_from_str "1RB---_0LC0LF_1RF0LD_1LE1LD_1LC1RE_1RA0RG_0LG1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_02 : ~halts (TM_from_str "1RB---_0LC0RD_0LF1LA_1RE1RD_0RB1LE_0LA0LG_1LG1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_03 : ~halts (TM_from_str "1RB---_0LC0RD_1LG0LD_0RE1LF_1RA0RG_1LB1LC_0LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_04 : ~halts (TM_from_str "1RB---_0LC0RE_0LD1LC_1RA1LF_0RF0RG_0LB0LF_1RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_05 : ~halts (TM_from_str "1RB---_0LC1LB_1RE0LD_1LA1LG_0RE0RF_1RB1RF_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_06 : ~halts (TM_from_str "1RB---_0LC1LB_1RE0LD_1LA1LG_0RE0RF_1RB1RF_1LF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_07 : ~halts (TM_from_str "1RB---_0LC1LB_1RF0LD_0RE1LE_1LA1LC_0RF0RG_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_08 : ~halts (TM_from_str "1RB---_0LC1LD_1RC1LB_0LE0LD_1RF0LC_0RG0LG_1RF0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_09 : ~halts (TM_from_str "1RB---_0LC1LD_1RC1LB_0LE0LD_1RF0RG_0RE0LG_0LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_10 : ~halts (TM_from_str "1RB---_0LC1LE_1RD1LB_1RC0LD_1RF0LB_1LC1RG_0RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_11 : ~halts (TM_from_str "1RB---_0LC1LG_1RE0LD_1LC1LF_1RB1RC_0LA0RC_1RF0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_12 : ~halts (TM_from_str "1RB---_0LC1RB_1RF0LD_1LE1LD_1LC1RE_1RA0RG_0LF1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_13 : ~halts (TM_from_str "1RB---_0LC1RB_1RF0LD_1LE1LD_1LC1RE_1RA0RG_0LG1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_14 : ~halts (TM_from_str "1RB---_0LC1RB_1RF0LD_1LE1LD_1LC1RE_1RA0RG_1LA1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_15 : ~halts (TM_from_str "1RB---_0LC1RE_0LE1RD_1RC0RB_1RF1LE_0RD0LG_0LA1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_16 : ~halts (TM_from_str "1RB---_0RC0LC_0LD1LC_0LE0RG_1RA0LF_1LD1LE_0RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_17 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RG_1LE1LC_1LA1LF_0LD1RA_0LB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_18 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RD_1RE1RD_0LF1LE_1LA0LG_1LC1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_19 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1LC_0LE0LG_0RA1LF_1RC1RF_1RE1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_20 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LA_1LE1RD_0LG0LF_1LD1LF_0RA0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_21 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LA_1LE1RD_0LG0LF_1LD1LF_0RA1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_22 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LA_1LE1RD_1RB0LF_1LD1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_23 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LA_1LE1RD_1RB0LF_1LD1LF_0RA0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_086_24 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LE_1LE1RD_1RB0LF_1LD1LF_0RA0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
