(* IND7_128.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 128) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_128_00 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD1LG_1RE1RD_0LF1LA_---0LC_0LA1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_01 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD1LG_1RE1RD_0LF1LA_---0LC_0LE1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_02 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD0LA_---0LE_0RG1LF_1LB1RD_0RF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0LA_---0RE_0RG1LF_1LB0RC_0RF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_04 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0LA_---1LB_0RF0LB_0RG1RF_1RB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_05 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0LA_1LB1RE_---0LF_0RG1LD_0RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_06 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD0LA_1RG0LE_1LF1LE_1LD1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_07 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD1LA_1LF0LE_---1LD_0LA0RE_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_08 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD1LA_1LF0LE_---1LD_0LA1LF_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_09 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD1LA_1LF0LE_---1LD_1LB0RE_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_10 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD1LA_1LF0LE_---1LD_1LB1LF_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_11 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD1LA_1LF0LE_---1LD_1LG0RE_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_12 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD1LA_1LF0LE_---1LD_1LG1LF_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_13 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD1LA_1RF0LE_---1LD_0LA1LF_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_14 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD1LA_1RF0LE_---1LD_1LB1LF_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_15 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD1LA_1RF0LE_---1LD_1LG1LF_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_16 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1LC_1LA1LE_---0LF_1LC0LE_1RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_17 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA0RG_0RE1RD_1LF0LE_0LA1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_18 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA1RB_1LG0LE_1RF1LD_0RC---_0LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_19 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA1RB_1RG0LE_1RF1LD_0RC---_0LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_20 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD1RB_0LA1LC_0RC0LF_1LC1LG_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_21 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD1RB_0LA1LC_0RC0LF_1RC1LG_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_22 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD1RB_0LA1RE_0RC0LF_1LC1LG_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_23 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1LC_1LA0LC_---0RF_1RG1RF_0LC0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_128_24 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1LC_1RA0LC_---0RF_1RG1RF_0LC0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
