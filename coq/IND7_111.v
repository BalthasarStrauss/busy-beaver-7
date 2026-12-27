(* IND7_111.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 111) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_111_00 : ~halts (TM_from_str "1RB0RD_0RC---_1RD1RA_0LE0LA_0LA0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_01 : ~halts (TM_from_str "1RB0RD_1LC0LA_0LD1RC_1RG0LE_1LF1LE_1LD1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_02 : ~halts (TM_from_str "1RB0RD_1LC0LG_1LD1LC_1RE1RD_0LB1LF_1RA1LF_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_03 : ~halts (TM_from_str "1RB0RD_1RC0LA_0LD0LG_1RG0LE_1LF1LE_1LD1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_04 : ~halts (TM_from_str "1RB0RD_1RC0LA_0LD1RC_1RG0LE_1LF1LE_1LD1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_05 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LC_1RC1LE_1LD1LE_0RG---_1RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_06 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LC_1RC1LE_1LD1RA_0RG---_1RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_07 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LB1RD_1RC1RE_1RA0LF_0LG1LE_1LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_08 : ~halts (TM_from_str "1RB0RD_1RC1LC_1RD0RA_1RE1RD_0LF1LE_1LB0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_09 : ~halts (TM_from_str "1RB0RD_1RC1RE_0LD1RB_1RC1LD_1RA0LF_0LG1LE_1LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_10 : ~halts (TM_from_str "1RB0RE_0LC0LA_---1LD_1RA0LF_0LD0RC_1LG1LF_1LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_11 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RA1LD_0LE1LC_1LA0RF_0RG---_1RG1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_12 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RA1LD_1LB1LC_---0RF_0RG---_1RG1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_13 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RA1LD_1LB1LC_---0RF_0RG0LC_1RG1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_14 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RA1LD_1LB1LC_0RG1RF_0LA---_1RG1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_15 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RA1LD_1LB1LC_1RG0RF_0RE---_1RG1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_16 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RA1LD_1LE1LC_0LC0RF_0RG---_1RG1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_17 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RA1LD_1LE1LC_1LF0RG_1RF1RB_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_18 : ~halts (TM_from_str "1RB0RE_0LC0LG_1RA0LD_1LE1LD_1LF0RG_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_19 : ~halts (TM_from_str "1RB0RE_0LC0RA_---0LD_1LE1LC_1RB0LF_1LG1LD_1LA1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_20 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RF0LD_1LE1LG_1RB1RE_0RA---_0LD1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_21 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RF0LD_1LE1LG_1RB1RE_0RA---_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_22 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RF0LD_1LE1LG_1RB1RE_0RA---_1LE1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_23 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RF0LD_1LE1LG_1RB1RE_0RA---_1RG1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_111_24 : ~halts (TM_from_str "1RB0RE_0LC1RB_1RA0LD_1LE1LD_1LF0RG_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
