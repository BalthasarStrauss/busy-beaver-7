(* IND7_014.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 14) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_014_00 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RB_0LE1LD_0RF1LF_1RA0RD_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_01 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RC_0RE1RF_1LE1LF_1LG0LA_1LB0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_02 : ~halts (TM_from_str "1RB0RC_0RC0RB_1RD1RA_1LE0LA_0RB0LF_1LG---_1LG0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_03 : ~halts (TM_from_str "1RB0RC_1LA---_1LF0RD_1RE1RD_1RC1LE_0LA0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_04 : ~halts (TM_from_str "1RB0RC_1LA0LC_1LF0RD_1RE1RD_1RC1LE_0LA1LG_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_05 : ~halts (TM_from_str "1RB0RC_1LA0LD_1LB1RC_0LE1RA_0LF1LE_1LB0LG_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_06 : ~halts (TM_from_str "1RB0RC_1LA0LD_1LB1RC_0LE1RA_0LF1LE_1LB0LG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_07 : ~halts (TM_from_str "1RB0RC_1LB0RC_1LF0RD_1RE1RD_1RC1LE_0LA0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_08 : ~halts (TM_from_str "1RB0RC_1LB1LC_0RD1RG_1LE1RD_0LF0RA_1LB---_0LD0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_09 : ~halts (TM_from_str "1RB0RC_1LC0LA_1LE1RD_---0RB_0RG0LF_1LA1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_10 : ~halts (TM_from_str "1RB0RC_1LC1LD_1LE0RB_1RC0RG_---0LF_1LA1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_11 : ~halts (TM_from_str "1RB0RC_1LC1RA_---1RD_1RE1LD_1RG0LF_0RE1LE_0LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_12 : ~halts (TM_from_str "1RB0RC_1LC1RA_---1RD_1RE1LD_1RG0LF_0RE1LE_1RB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_13 : ~halts (TM_from_str "1RB0RC_1LC1RA_---1RD_1RE1LD_1RG0LF_0RE1LE_1RB0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_14 : ~halts (TM_from_str "1RB0RC_1LC1RA_---1RD_1RE1LD_1RG0LF_0RF1LE_0LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_15 : ~halts (TM_from_str "1RB0RC_1LC1RA_---1RD_1RE1LD_1RG0LF_0RF1LE_1RB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_16 : ~halts (TM_from_str "1RB0RC_1LC1RA_---1RD_1RE1LD_1RG0LF_0RF1LE_1RB0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_17 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RG1RD_1RE1LD_1RA0LF_0RE1LE_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_18 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RG1RD_1RE1LD_1RA0LF_0RE1LE_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_19 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RG1RD_1RE1LD_1RA0LF_0RE1LE_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_20 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RG1RD_1RE1LD_1RA0LF_0RF1LE_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_21 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD1RC_0RG1LE_---0LF_1LA1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_22 : ~halts (TM_from_str "1RB0RC_1RC1RB_1RD1LC_1LE0RB_---0LF_1LG1LE_0RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_23 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LA_1LE1RF_0RF0LF_0LG0RA_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_014_24 : ~halts (TM_from_str "1RB0RD_0RC0LC_0RD1LF_1RE0LD_1RF1RC_1LB0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
