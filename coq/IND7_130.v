(* IND7_130.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 130) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_130_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LC_1RE1RF_0RD---_0LG1RF_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_01 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD1LE_1RE0LG_0LB1RF_0RE0RD_0LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_0LE1RC_0LF1LG_---1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_0LE1RC_0LF1LG_---1LE_0LA1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_0LE1RC_0LF1RG_---1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_05 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA1LD_---1LE_1LG0RF_0LG1RE_0LA0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA1LD_---1LE_1LG0RF_0LG1RE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_07 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD0LC_1RE1RF_0RD---_0LG1RF_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_08 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RC1LD_0RB0LE_1LF1LE_0LD1RF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_09 : ~halts (TM_from_str "1RB1LC_1LC0LB_1LD1LA_0RE---_1RE1RF_0LA0LG_1RD0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_10 : ~halts (TM_from_str "1RB1LC_1LC1RB_1RE0LD_1LB1LD_1LG0RF_---1RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_11 : ~halts (TM_from_str "1RB1LC_1LC1RB_1RE0LD_1LB1LD_1RG0RF_---1RE_0LA0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_12 : ~halts (TM_from_str "1RB1LC_1LC1RB_1RE0LD_1LB1LD_1RG0RF_---1RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_13 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LD0LC_1RG1RE_0LF1RE_1RF1LA_0RD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_14 : ~halts (TM_from_str "1RB1LC_1RC1RB_0LD0LC_0LF0LE_1RE1LA_0RG---_1RF0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_15 : ~halts (TM_from_str "1RB1LC_1RC1RB_0LD0LC_0LF0LE_1RE1LA_0RG---_1RF1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_16 : ~halts (TM_from_str "1RB1LC_1RC1RB_0LD0LC_0LF0LE_1RE1LA_0RG---_1RF1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_17 : ~halts (TM_from_str "1RB1LC_1RC1RB_0LD0LC_1RF0LE_1RE1LA_0RG---_1RF0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_18 : ~halts (TM_from_str "1RB1LC_1RC1RB_0LD0LC_1RF0LE_1RE1LA_0RG---_1RF1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_19 : ~halts (TM_from_str "1RB1LC_1RC1RB_0LD0LC_1RF0LE_1RE1LA_0RG---_1RF1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_20 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0LC_1RG1RE_0LF1RE_1RF1LA_0RD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_21 : ~halts (TM_from_str "1RB1LD_0LC1LE_---1RD_1LA0LB_1LF1RE_1LD0RG_0LF1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_22 : ~halts (TM_from_str "1RB1LD_0LC1RB_0LE1RD_1LA0RC_0LF1LG_---1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_23 : ~halts (TM_from_str "1RB1LD_0LC1RB_0LE1RD_1LA0RC_0LF1LG_---1LE_0LA1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_130_24 : ~halts (TM_from_str "1RB1LD_0LC1RB_0LE1RD_1LA0RC_0LF1RG_---1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
