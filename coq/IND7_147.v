(* IND7_147.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 147) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_147_00 : ~halts (TM_from_str "1RB1RD_0RC0RF_0RD1RC_0LD1LE_1LA0LG_---1RB_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_01 : ~halts (TM_from_str "1RB1RD_0RC1RB_0LD---_0LE0RA_1RD0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_02 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RD1RC_0LD1LE_1LA0LF_1LC1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_03 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1LE0RA_0LC1RE_1LG1LF_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_04 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1RE0RA_0LC0LA_1LG1LF_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_05 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1RE0RA_0LC1RE_1LG1LF_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_06 : ~halts (TM_from_str "1RB1RD_1RC0RG_0RD1RC_0LD1LE_1LA0LF_1LC1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_07 : ~halts (TM_from_str "1RB1RE_0LC---_0LF0LD_1RE0LG_0RC0RA_1LD1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_08 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LD1LC_1LE1RA_1RF0LG_---0RA_0LC0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_09 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LD1LC_1LE1RA_1RF0LG_---0RA_0LC1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_10 : ~halts (TM_from_str "1RB1RE_0LC1RA_1LD1LC_1LA1LF_1RG0LF_0RC1LE_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_11 : ~halts (TM_from_str "1RB1RE_0LC1RA_1LD1LC_1LE1LB_1RF0LG_---0RA_0LD0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_12 : ~halts (TM_from_str "1RB1RE_0LC1RA_1LD1LC_1LE1LB_1RF0LG_---0RA_0LD1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_13 : ~halts (TM_from_str "1RB1RE_0LC1RA_1RD1LC_1RF1LE_0LC0LD_0RB0RG_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_14 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RB1LC_1RE1RD_0LF0RG_0LA1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_15 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RB1LC_1RE1RD_0LF1RG_0LA1LF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_16 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1RC_1RF0LE_1LC1LE_0RG0RA_0LB0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_17 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1RC_1RF0LE_1LC1LE_0RG0RA_0LC0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_18 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1RC_1RF0LE_1LC1LE_0RG0RA_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_19 : ~halts (TM_from_str "1RB1RF_0LC---_1RF0LD_1LE1LD_1LC1RE_0RG0RA_0LA0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_20 : ~halts (TM_from_str "1RB1RF_0LC---_1RF0LD_1LE1LD_1LC1RE_1LG0RA_0LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_21 : ~halts (TM_from_str "1RB1RF_0LC---_1RF0LD_1LE1LD_1LC1RE_1RG0RA_0LC0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_22 : ~halts (TM_from_str "1RB1RF_0LC---_1RF0LD_1LE1LD_1LC1RE_1RG0RA_0LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_23 : ~halts (TM_from_str "1RB1RF_0LC0LA_1RF0LD_1LE1LD_1LC1RE_1RB0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_147_24 : ~halts (TM_from_str "1RB1RF_0LC0LD_1LG0LD_1LE1LB_1LF1RE_1RA0RF_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
