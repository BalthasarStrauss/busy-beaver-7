(* IND7_090.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 90) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_090_00 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD1LC_1LA1RD_---1RF_1RG0RE_0LA0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_01 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD1LC_1LA1RD_---1RF_1RG0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_02 : ~halts (TM_from_str "1RB0LC_0LA1RB_1LD1LC_1LE1RD_1RF0LC_1LB0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_03 : ~halts (TM_from_str "1RB0LC_0LA1RB_1LD1LC_1LE1RD_1RF0LC_1RB0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_04 : ~halts (TM_from_str "1RB0LC_0LA1RB_1LD1RC_1RE0LG_---0RF_1LA1RE_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_05 : ~halts (TM_from_str "1RB0LC_0LA1RB_1LD1RC_1RE0LG_---1RF_1RB0RE_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_06 : ~halts (TM_from_str "1RB0LC_0LB1LC_1LD1LA_0LE0LF_1RF---_0RF1RG_0RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_07 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LE1LA_0RB1RF_1LF---_1RG1RF_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_08 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1LC_0RE1RD_0LE1LF_1LA0LD_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_09 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1LC_0RE1RD_0LE1LF_1LA0RD_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_10 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1LC_0RE1RD_0LE1LF_1LA0RE_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_11 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1LC_0RE1RD_0LE1LF_1LA1LA_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_12 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1LC_0RE1RD_0LE1LF_1RE1LA_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_13 : ~halts (TM_from_str "1RB0LC_0RC1RB_0LD0LC_0LE1RG_1RF1LA_0RE---_1RG1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_14 : ~halts (TM_from_str "1RB0LC_1LA0LD_0RB0RG_1RC0LE_1LF1LE_1LD1RF_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_15 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD0LE_1LA1RB_---0LF_1LG1LF_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_16 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LC_1LA1RD_---1RF_0RG0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_17 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LA_0LE1LD_1LF1RF_1RE1RG_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_18 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD1LC_1LA1RD_---1RF_0RG0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_19 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_1RE1LA_---0RF_1RG1RE_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_20 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD0LC_1RE1LA_0RD0RF_0LB1LD_1RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_21 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE1LA_---0RE_1LF0RF_1RG1RF_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_22 : ~halts (TM_from_str "1RB0LC_1LC1LB_1LD1RC_1RE0LB_---1RF_1RG0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_23 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RG1LD_1LE1LD_1LA1RE_---0RB_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_090_24 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LD0LC_1RE1LA_0RD0RF_0LB1LD_1RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
