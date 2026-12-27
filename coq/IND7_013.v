(* IND7_013.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 13) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_013_00 : ~halts (TM_from_str "1RB0LG_1RC1RG_0RD1LD_1RE0LC_1LF0RA_---1LA_1RB0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_01 : ~halts (TM_from_str "1RB0LG_1RC1RG_0RD1LD_1RE0LC_1LF0RG_---1LA_1RB0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_02 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LC_0RC0LE_1LF1LB_0RA---_1RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_03 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1RC_1LE1LG_---0LF_1LA0LD_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_04 : ~halts (TM_from_str "1RB0RA_0RC1RD_1RD---_1RE0LA_1LF0RG_0LG0LF_0LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_05 : ~halts (TM_from_str "1RB0RA_1LB1LC_0RD1LG_1LF1RE_---1RD_0RC0RF_0LB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_06 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RD1LC_1RA0LE_0RD1LD_1RB0RG_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_07 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RD1LC_1RA0LE_0RE1LD_1RB0RG_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_08 : ~halts (TM_from_str "1RB0RA_1LC1RG_---1RD_1RE1LD_1RA0LF_0RE1LE_1RB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_---1RD_1RE1LD_1RA0LF_0RF1LE_1RB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_10 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD0LA_0LE---_1LF1LE_0RG1LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_11 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0LA_0LE---_1LF1LE_0RG1LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_12 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD0LA_0LE---_1LF1LE_0RB1LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_13 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD0LA_0LE---_1LF1LE_0RG1LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_14 : ~halts (TM_from_str "1RB0RB_1LB1RC_0LA1RD_0RE0RD_1LF1LG_0LE---_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_15 : ~halts (TM_from_str "1RB0RB_1LB1RC_0RA1RD_0RE0RD_1LF1LC_0LG---_1LF0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_16 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RD1RC_1LE1LD_1LF1RE_0RA0LD_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_17 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RD1RC_1LE1LD_1LF1RE_0RA0LD_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_18 : ~halts (TM_from_str "1RB0RB_1LC1LB_0RF1LD_0RE0LB_1RA1RE_---0RG_1RA1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_19 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LE0LD_0LC1LG_0RF---_0RA1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_20 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RD0RA_1LE1RD_---0LF_0LA1LF_0RD1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_21 : ~halts (TM_from_str "1RB0RB_1RC0RG_1RD0LG_1LE1LD_1LF1RE_0RA0LD_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_22 : ~halts (TM_from_str "1RB0RB_1RC0RG_1RD1RC_1LE1LD_1LF1RE_0RA0LD_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_23 : ~halts (TM_from_str "1RB0RB_1RC0RG_1RD1RC_1LE1LD_1LF1RE_0RA0LD_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_013_24 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RB_0LE1LD_0RF1LF_1RA0LE_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
