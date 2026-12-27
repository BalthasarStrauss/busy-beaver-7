(* IND7_133.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 133) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_133_00 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD1LF_0LF0LE_---1LA_1RG1LF_1LB0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_01 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD1LF_0LF0LE_---1LA_1RG1LF_1LE0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_02 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD1LF_0LF0LE_---1LA_1RG1LF_1RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_03 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD1LF_0LF0LE_---1LA_1RG1LF_1RB0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_04 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD1LF_0LF0LE_---1LA_1RG1LF_1RG0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_05 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD1RF_0LF0LE_---1LA_1RG1LF_1LE0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_06 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD1RF_0LF0LE_---1LA_1RG1LF_1RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_07 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0RD_0LG1LA_1LD0LF_1RG1LE_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_08 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0RD_0LG1LA_1RD0LF_1RG1LE_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_09 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RB_0LG1LA_1LD0LF_1RG1LE_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_10 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RB_0LG1LA_1RD0LF_1RG1LE_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_11 : ~halts (TM_from_str "1RB1LE_0LC0RA_0LA1RD_0RB0RC_1LF---_1LC1LG_0LF0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_12 : ~halts (TM_from_str "1RB1LE_0LC0RC_0RG1LD_1LA0LC_1RF1RE_0LD1LF_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_13 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LA0LD_1RE1LG_1LA0RA_0RC1RF_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_14 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LA0LD_1RE1LG_1LA1LA_0RC1RF_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_15 : ~halts (TM_from_str "1RB1LE_0LC1RB_0RG1LD_1RD1LA_0LF0LE_0LB1RD_1RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_16 : ~halts (TM_from_str "1RB1LE_0LC1RB_0RG1LD_1RD1LA_0LF0LE_0LG1RD_1RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_17 : ~halts (TM_from_str "1RB1LE_0LC1RD_1RD0LD_1LA0RA_1RB0LF_1LC1LG_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_18 : ~halts (TM_from_str "1RB1LE_0RC---_0LD0RD_0LA1LD_1LF0RE_1RG0LD_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_19 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RA_0LE0LA_0RD0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_20 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD0LA_1LA0RG_0LC0LE_0RB---_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_21 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD1RB_1LA1LC_1LF1LC_1RC0LG_0LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_22 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RE_0LA1LD_1LF1RG_0LC---_0RB0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_23 : ~halts (TM_from_str "1RB1LE_1LB0RC_0RG1LD_1LA0LC_1RF1RE_0LD1LF_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_133_24 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LD1RC_1RD1LA_0LF0LE_1RG1RC_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
