(* IND7_087.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 87) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_087_00 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0LA_0LE1LF_1LG1RC_1LD0RB_1LA0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_01 : ~halts (TM_from_str "1RB---_1LC0LB_0RD1LB_1RF1LE_0LD1LG_0RG0RD_1LA0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_02 : ~halts (TM_from_str "1RB---_1LC0LB_1RD1LB_1LA0RE_1RG1LF_0LE1LD_0RD0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_03 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1LD_1RE0LD_1RA0RF_0RG0LC_1RG0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_04 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1LD_1RE0LD_1RA0RF_0RG0LD_1RG0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_05 : ~halts (TM_from_str "1RB---_1LC0LE_0LB0RD_1LF1RC_0LF1RA_1LG1LD_1LA1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_06 : ~halts (TM_from_str "1RB---_1LC0LG_1LE1RD_0LB0RC_1LF1LC_1LA1LG_0LE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_07 : ~halts (TM_from_str "1RB---_1LC0RC_0RB1RD_1RE1RD_0LF1LE_1LA0LG_1RB1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_08 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1RC_1RB0LE_1LF1LE_1LD1RF_1RA1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1RC_0LE1LD_1LA0LF_1RB1LE_0RB1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_10 : ~halts (TM_from_str "1RB---_1LC1RB_0LB0LD_1LE1LD_1RF1LA_1RG0RG_0RC1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_11 : ~halts (TM_from_str "1RB---_1LC1RB_0LF0LD_1LE1LD_1RF1LA_0LA0RG_0RC1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_12 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RC_0LE1RG_1LF1LE_1LA1LB_1RD1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_13 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LG_1RB0LE_1LF1LE_1LD1RF_1RA1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_14 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1RB_1RE1LD_0RB0LF_0LA1LE_0LC1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_15 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1RC_1RB0LE_1LF1LE_1LD1RF_1RA1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_16 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RC_0LE1LD_1LA0LF_1RB1LE_0RB0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_17 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RC_0LE1LD_1LA0LF_1RB1LE_0RB1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_18 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0LF_1RE0RG_0LB1RD_1LA1LC_0LE1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_19 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RE_1RE1RD_0LF0LB_0LA1LG_0LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_20 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1RC_0LE1LD_1RG0LF_1LA1LE_0RG0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_21 : ~halts (TM_from_str "1RB---_1RC1RB_0LD1LC_0LF0LE_1RG1LD_0LG1LA_0RE0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_22 : ~halts (TM_from_str "1RB---_1RC1RB_0LD1LC_0LF0LE_1RG1LD_1RG1LA_0RE0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_23 : ~halts (TM_from_str "1RB---_1RC1RB_0LD1LC_1LF0LE_1RG1LD_0RD0LA_0RE0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_087_24 : ~halts (TM_from_str "1RB---_1RC1RB_0LD1LC_1LF0LE_1RG1LD_0RD1LA_0RE0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
