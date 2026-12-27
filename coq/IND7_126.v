(* IND7_126.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 126) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_126_00 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1RE1RD_0LF0LA_0LG1LF_1RB1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_01 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1RE1RD_0LF0LA_0LG1LF_1RB1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_02 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1RE1RD_0LF0LA_0RG1LF_0LA1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_03 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1RE1RD_0LF0LA_0RG1LF_1LB1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_04 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1RE1RD_0LF0LA_0RG1LF_1RG1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_05 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1RE1RD_0LF0LA_1LG1LF_1RD0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_06 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1RE1RD_0LF0LA_1RB1LG_0LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_07 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RF1LD_0LE0RG_1LA1RB_0RD1RF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_08 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RF1LD_0LE1RG_1LA1RB_0RD1RF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_09 : ~halts (TM_from_str "1RB1LA_1LB0RC_1RD1RC_0LE1LA_1LG0LF_---1LE_1LC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_10 : ~halts (TM_from_str "1RB1LA_1LB0RC_1RD1RC_0LE1LA_1LG0LF_---1LE_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_11 : ~halts (TM_from_str "1RB1LA_1LB0RC_1RD1RC_0LE1LA_1RG0LF_---1LE_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_12 : ~halts (TM_from_str "1RB1LA_1LC0LB_0LD1LA_1RD0RE_1RE0RF_1LF0RG_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_13 : ~halts (TM_from_str "1RB1LA_1LC0LB_0LD1RA_1RD0RE_1RE0RF_1LF0RG_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_14 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RD1RC_0LE1LA_---0LF_1LG1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_15 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RD1RC_0LE1LA_0LA0LF_---1LG_1RC1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_16 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RD1RC_0LE1RA_1RC0LF_1LA1LG_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_17 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LE1LA_1RC1RD_0LG0LF_---1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_18 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LE1LA_1RC1RD_0LG0LF_---1LE_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_19 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD1LC_1RE1RD_0LF1LA_1LC0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_20 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD1LC_1RE1RD_0LF1LA_1RC0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_21 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RD1LC_0RE0LA_0RF1RE_1LC1RG_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_22 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RD1LC_0RE0LA_1RF1RE_0LA0RG_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_23 : ~halts (TM_from_str "1RB1LA_1LC0RE_---0LD_1RA1LE_0LA1RF_0RG1LD_0RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_126_24 : ~halts (TM_from_str "1RB1LA_1LC0RE_---1LD_0LE0LD_1RF1RE_1RG1LC_0LA1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
