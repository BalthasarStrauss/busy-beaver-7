(* IND7_031.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 31) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_031_00 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LC1LD_---0LE_1LF1LD_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_01 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LC1LD_---0LE_1LF1RC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_02 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD---_1LF0LE_1LC0RE_0RB0RE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_03 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD---_1LF1LE_---0LD_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_04 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD0LE_---1LC_1LF1LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_05 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD0LE_---1LC_1LF1RC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_06 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD0RG_1LF1LE_---0LD_0RC1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_07 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD1LD_1LF1LE_---0LD_0RB0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_08 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LC1LD_---0LE_1LF1LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_09 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LC1RD_---0LE_1LF1LD_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_10 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0LE_---1LC_1LF1LD_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_11 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0LE_---1RC_1LF1LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_12 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1LD_1LF1LE_---0LC_0RB0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_13 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1LD_1LF1LE_---0LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_14 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1LD_1RF1LE_---0LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_15 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD---_0LD0LE_1LF1LD_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_16 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0LE_0LC---_1LF1LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_17 : ~halts (TM_from_str "1RB1LA_1RC1LF_1LD0RG_1LD0LE_---0LF_0RA0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_18 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD1RD_1LE1RC_0LA---_1RB0LG_0RC1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_19 : ~halts (TM_from_str "1RB1LB_0RC1LB_1LD0RE_1LA0LG_1RF1RE_1RC1LF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_20 : ~halts (TM_from_str "1RB1LB_1LB0LC_1LD1LC_0RE1RG_---0RF_1RD1RE_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_21 : ~halts (TM_from_str "1RB1LB_1LB0LC_1LD1LC_0RE1RG_---0RF_1RG1RE_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_22 : ~halts (TM_from_str "1RB1LB_1LB1RC_1LA1RD_0RE0RD_1LF1LG_0LE---_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_23 : ~halts (TM_from_str "1RB1LB_1LC0RF_0RB0LD_1LE1LD_0RA1RE_---0RG_1RE1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_031_24 : ~halts (TM_from_str "1RB1LB_1LC0RG_0RD0RA_1LA0RE_1RF1RE_1RD1LF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
