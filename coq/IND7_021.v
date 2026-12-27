(* IND7_021.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 21) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_021_00 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LD1RC_---0LE_1LF1LD_0RB0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_01 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LD1RC_---0LE_1LF1LD_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_02 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LE0RD_0RB1LD_0LF---_1LD0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_03 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LE1RD_0RB1LD_---0LF_1LD0RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_04 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LE1RD_0RB1LD_---0LF_1LD1LE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_05 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LA0RG_1RE1LB_1RF1RD_1RC1RG_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_06 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LC1LD_0RE0LF_---0LA_0LG1LF_0RA0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_07 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0RG_0LE---_0LF0LE_1LB1LF_1RF1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_08 : ~halts (TM_from_str "1RB1LA_0RC0RE_0RD0LG_1LA---_1RF1RE_1LC1RD_0LB1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_09 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LC0LD_1LE0LG_0RB1LE_1RA1RF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_10 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LC0LD_1LE1LG_0RB1LE_1RA1RF_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_11 : ~halts (TM_from_str "1RB1LA_0RC0RG_0LD0LE_1LC---_1LF0RC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_12 : ~halts (TM_from_str "1RB1LA_0RC0RG_0LD0LE_1LC---_1LF1LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_13 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD0LE_1RC---_1LF1LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_14 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD0LF_0LE---_1LF1LC_0RB0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_15 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD1LE_0LC---_1LF0LF_0RB0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_16 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LD0LA_0LA1LE_0RF0LG_0RD1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_17 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LD0LF_0LA1LE_0RF0LG_0RD1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_18 : ~halts (TM_from_str "1RB1LA_0RC1LG_1LD1RF_0RE0LA_---0RF_1RC1RG_1RE0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_19 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LE0RA_---0LF_1LG1LF_0RC0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_20 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_1LE1RB_0LG0LF_---1LE_0RA0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_21 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_1LE1RB_0LG0LF_---1LE_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_22 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_1LE1RB_1LG0LF_---1LE_0RD0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_23 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_1LE1RB_1LG0LF_---1LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_021_24 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_1LE1RB_1RG0LF_---1LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
