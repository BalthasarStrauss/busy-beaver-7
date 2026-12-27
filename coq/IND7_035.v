(* IND7_035.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 35) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_035_00 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD---_1RE1RD_1RF1LE_1LG0RD_0LB0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_01 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD1RE_0LC0LB_0RB0RE_1LF0LA_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_02 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD1RE_0LC0RB_0RB0RE_1LF0LA_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_03 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD1RE_0LC0RG_0RB0RE_1LF0LA_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_04 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD1RE_0LC1LD_0RB0RE_1LF0LA_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_05 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD1RE_0LC1LE_0RB0RE_1LF0LA_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_06 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD1RE_0LC1LF_0RB0RE_1LF0LA_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_07 : ~halts (TM_from_str "1RB1LG_0RC1RB_1RD1LD_1LC0LE_0LF1LE_0RG0RA_1RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_08 : ~halts (TM_from_str "1RB1LG_1LB0LC_0RD0LF_1RE1RD_1RA0RD_---1LB_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_09 : ~halts (TM_from_str "1RB1LG_1LB1LC_0RD0RG_1LG0RE_1RF1RE_1RD1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_10 : ~halts (TM_from_str "1RB1LG_1LB1LC_0RD1LC_1LG0RE_1RF1RE_1RD1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_11 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RD1LC_1LG0RE_1RF1RE_1RD1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_12 : ~halts (TM_from_str "1RB1LG_1LC---_0RD1LC_1LG0RE_1RF1RE_1RD1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_13 : ~halts (TM_from_str "1RB1LG_1LC0LA_0RD1LC_1LB0RE_1RF1RE_1RD1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_14 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RB1LC_1RE1RD_1RF1LE_1LG0RD_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_15 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LC0LD_0RA0LG_1RF1RE_1RA1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_16 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE1LC_0RB1LE_1RA1RF_0RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_17 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE1LC_0RB1LE_1RA1RF_1RB1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_18 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE1LC_0RB1LE_1RA1RF_1RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_19 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE1LC_0RB1LE_1RG1RF_1RB1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_20 : ~halts (TM_from_str "1RB1LG_1LC1LB_0RD0RB_1LG0RE_1RF1RE_1RD1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_21 : ~halts (TM_from_str "1RB1LG_1LC1LB_0RE1RD_1RC0RD_1LE1RF_0LA1RF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_22 : ~halts (TM_from_str "1RB1LG_1LC1LB_0RF1RD_0RE0RD_0RF1RE_1LA1RF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_23 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LE0RB_1RC0RF_1LA1LE_1RB1RF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_035_24 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD1LC_1LB0RE_1RF1RE_1RD1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
