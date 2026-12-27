(* IND7_136.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 136) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_136_00 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD0RD_0RE1RD_0LE1LA_---0LG_1RC1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_01 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD0RD_1RE1RD_0LF1LB_---0LG_1RC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_02 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD0RD_1RE1RD_0LF1RB_---0LG_1RC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_03 : ~halts (TM_from_str "1RB1LF_1RC1LB_1RD0RD_0RE1RD_0LE1LA_---0LG_1RC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_04 : ~halts (TM_from_str "1RB1LF_1RC1LB_1RD0RD_1RE1RD_0LF1LB_---0LG_1RC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_05 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD0RE_0LE1RF_0LA0LB_1RG1LA_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_06 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD1LC_0LE0RG_0LC0LA_---1LB_0RE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_07 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD0RA_1RE0RG_1LB0LF_0LE0LA_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_08 : ~halts (TM_from_str "1RB1LG_0LC---_1RE1LD_1LC0RF_1RF1RE_0LG1RD_0LA1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_09 : ~halts (TM_from_str "1RB1LG_0LC0LG_1LD1LC_1RE1RD_1RF1LE_0LB0RD_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_10 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LD1LC_1RE1RD_0LG1LF_1RB1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_11 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LG1LD_1LA---_1RF1RE_0RB1LF_1LG0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_12 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LD1LC_1LA1RF_1RF1RE_0LG1RB_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_13 : ~halts (TM_from_str "1RB1LG_0RC0RD_1RD0LA_0LE1RB_---0LF_1LC1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_14 : ~halts (TM_from_str "1RB1LG_0RC0RG_0LD0LA_1LE1RD_1RA0LF_1LD1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_15 : ~halts (TM_from_str "1RB1LG_1LC---_0LD1LC_1RE0LA_0RE0RF_1RC1RF_1LB1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_16 : ~halts (TM_from_str "1RB1LG_1LC0LA_1LD1LC_1RE1RD_0LG0RF_0LA0RD_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_17 : ~halts (TM_from_str "1RB1LG_1LC0LA_1LD1LC_1RE1RD_0LG0RF_1LB0RD_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_18 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD1LC_---0RE_0RF1RE_1LA0LA_0LC1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_19 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RD1LB_0LF0RE_0RF1RE_0LC0LA_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_20 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LD0LC_1LA0LD_0RF---_1RF0RC_0LA1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_21 : ~halts (TM_from_str "1RB1LG_1LC1LB_1LD1RC_1RE0LB_---0RF_1RA1RE_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_22 : ~halts (TM_from_str "1RB1LG_1LC1LC_1RD1LB_0LF0RE_0RF1RE_0LC0LA_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_23 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RB1LC_---0RE_1RF1RE_0LA0LC_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_136_24 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RB1LC_---0RE_1RF1RE_0LG0LC_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
