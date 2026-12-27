(* IND7_146.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 146) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_146_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD1LC_1LA1RD_---1RF_1RG0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA1RD_1LD1LE_---1LG_1RG0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0LF_1LA1RD_1LD1LE_1RG0RB_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_03 : ~halts (TM_from_str "1RB0LE_1LC1RG_---1RD_0LA1RD_1LF1LE_1LA1RF_1LD0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_04 : ~halts (TM_from_str "1RB0LF_1LB1RC_---1RD_1RE0RC_0LA0LC_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_05 : ~halts (TM_from_str "1RB0LF_1LC1RD_---0RB_1RE0RB_0LA1RE_1LG1LF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_06 : ~halts (TM_from_str "1RB0RG_0LC0LE_0LE0LD_1LC1LD_0LF1RA_1RF0RA_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_07 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LF1LD_1LG0RC_0LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_08 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LF1LD_1LG0RC_0LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_09 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LG1LD_---0RA_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_10 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LG1LD_---0RA_1RE1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_11 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LG1LD_---0RC_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_12 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LG1LD_---0RC_1RE1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_13 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LG1LD_---1RE_1LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_14 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LG1LD_---1RE_1LB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_15 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LG1LD_0LA0RA_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_16 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LG1LD_0LA0RC_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_17 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LG1LD_0LC0RA_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_18 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LG1LD_0LC0RC_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_19 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RF0LE_0LG1LD_1RB0RF_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_20 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RG0LE_0LF1RE_1LB1LD_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_21 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_1RG0LE_0LF1RE_1LB1LD_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_22 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LF_1LE0RA_0LC1RE_1LG1LF_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_23 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LF_1RE0RA_0LC0LA_1LG1LF_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_146_24 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LF_1RE0RA_0LC1RE_1LG1LF_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
