(* IND7_010.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 10) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_010_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_0LE0LC_1RF1RE_0LG1LF_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_---1LD_0LE0LG_1RF1RG_0RA1LA_1RE0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_02 : ~halts (TM_from_str "1RB0LF_1LC1LB_0LE0LD_0RE0LB_1LF---_0RF1RG_1RA0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_03 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RF0LD_0LE0LG_1RC---_1RA0RF_1LG0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_04 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RG_1LE1RC_0LF1LE_0RA1LA_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_05 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RG_1LF0LE_---1LD_0RC0RA_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_06 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1LD_1RE0LC_1LF0RA_---1LG_1RB0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_07 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1LD_1RE0LC_1LF0RG_---1LG_1RB0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_08 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0RC_1LE1RB_1LC0LA_0LG---_1LG1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_09 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_1RC1LE_0RF0LD_1LA1RA_0RB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_10 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RE_0RF1LC_---0LC_1LA1RA_0RB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_11 : ~halts (TM_from_str "1RB0LG_0LB1LC_0RD1LC_1LA0RE_1RF1RE_1RD1LF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_12 : ~halts (TM_from_str "1RB0LG_0LC0RC_1RD1LC_1RB1RE_1RD1RF_---1RG_0RA1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_13 : ~halts (TM_from_str "1RB0LG_0LC0RC_1RD1LC_1RB1RE_1RD1RF_---1RG_0RD1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_14 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RD1LC_1RB1RE_1RD1RF_---1RG_0RA1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_15 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RD1LC_1RB1RE_1RD1RF_---1RG_0RD1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_16 : ~halts (TM_from_str "1RB0LG_0LC1LB_0RC0RD_1RE1RD_1RF1LE_1LA0RD_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_17 : ~halts (TM_from_str "1RB0LG_0LC1LC_0RD1LC_1LA0RE_1RF1RE_1RD1LF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_18 : ~halts (TM_from_str "1RB0LG_0LC1RB_0RD1LC_1LA0RE_1RF1RE_1RD1LF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_19 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1RE_1RC1LD_1RC1RF_---1RA_0RA1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_20 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1RE_1RC1LD_1RC1RF_---1RA_0RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_21 : ~halts (TM_from_str "1RB0LG_0RC0RB_0RD1LG_1LE---_0LD0LF_0RA1RD_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_22 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0RG_0LE---_0RF1LE_0LC1RB_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_23 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LC1LD_0RE1RF_---0LF_1RA1LF_0RA1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_010_24 : ~halts (TM_from_str "1RB0LG_0RC1LB_0LC0RD_1RE1RD_1RF1LE_1LA0RD_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
