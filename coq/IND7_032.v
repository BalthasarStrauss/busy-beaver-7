(* IND7_032.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 32) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_032_00 : ~halts (TM_from_str "1RB1LB_1LC0RG_0RD1LC_1LA0RE_1RF1RE_1RD1LF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_01 : ~halts (TM_from_str "1RB1LB_1LC1LB_0RD1RC_0RE0RG_1LF---_0LF0LA_1LA1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_02 : ~halts (TM_from_str "1RB1LB_1LC1RB_0RE0LD_0RA1LD_0RG0RF_---1RE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_03 : ~halts (TM_from_str "1RB1LB_1LC1RF_0RE0LD_1LE1LD_0RF1RG_---0RB_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_04 : ~halts (TM_from_str "1RB1LB_1LC1RF_0RG0LD_1LE1LD_0RF1RG_---0RB_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_05 : ~halts (TM_from_str "1RB1LB_1RC1LB_0LD0RG_1LF1LE_---0LD_0RC1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_06 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD1LC_1LB0RE_1RF1RE_1RD1LF_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_07 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD1RE_1LD1LB_---1RA_0RG0RF_1LG0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_08 : ~halts (TM_from_str "1RB1LC_1LA---_0RD0LA_1LE1RE_1RF0LD_1RB1RG_0RF0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_09 : ~halts (TM_from_str "1RB1LC_1LB1LC_0RD1LE_1RA1RD_0LG0RF_---1RC_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_10 : ~halts (TM_from_str "1RB1LC_1LB1LC_0RD1LE_1RA1RD_0LG0RF_1LB1RC_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_11 : ~halts (TM_from_str "1RB1LC_1LB1LC_0RD1LG_1RF1RE_---1RD_1RA0RF_0LB1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_12 : ~halts (TM_from_str "1RB1LC_1LC---_0RF0LD_1LE1LD_0LC1RE_0RA0RG_1RG1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_13 : ~halts (TM_from_str "1RB1LC_1LC0LA_0RD1LB_1RA0RE_---0RF_1RG1RF_1RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_14 : ~halts (TM_from_str "1RB1LC_1LC1LA_0LF0RD_1LE1RD_0RB1RE_---0LG_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_15 : ~halts (TM_from_str "1RB1LC_1LC1LA_0LF0RD_1RE1RD_0RB0LD_---0LG_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_16 : ~halts (TM_from_str "1RB1LC_1LC1LA_0LF0RD_1RE1RD_0RB1RE_---0LG_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_17 : ~halts (TM_from_str "1RB1LC_1LC1LB_0LF0RD_1LE1RD_0RB1RE_---0LG_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_18 : ~halts (TM_from_str "1RB1LC_1LC1LB_0LF0RD_1RE1RD_0RB0LD_---0LG_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_19 : ~halts (TM_from_str "1RB1LC_1LC1LB_0LF0RD_1RE1RD_0RB1RE_---0LG_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_20 : ~halts (TM_from_str "1RB1LC_1LC1LB_0RF1LD_0RE0LB_1RA1RE_---0RG_0LD1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_21 : ~halts (TM_from_str "1RB1LC_1LC1LB_0RF1LD_0RE0LB_1RA1RE_---0RG_1LD1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_22 : ~halts (TM_from_str "1RB1LC_1LC1LB_0RF1LD_0RE0LB_1RA1RE_---0RG_1RA1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_23 : ~halts (TM_from_str "1RB1LC_1LC1LB_0RF1LD_0RE0LB_1RA1RE_---0RG_1RE1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_032_24 : ~halts (TM_from_str "1RB1LD_0LC0RF_0LD1LC_0RE0LG_1RF1RE_1LB1LA_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
