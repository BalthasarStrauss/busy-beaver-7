(* IND7_082.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 82) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_082_00 : ~halts (TM_from_str "1RB---_0LC1RA_0LE0LD_1LC0RD_0RA0RF_0RG0RC_1LB1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_01 : ~halts (TM_from_str "1RB0LA_1LC0RF_---1LD_0LE0LC_0RA0RE_1RG1RF_1RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_02 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD0RF_0RE1LA_---1RC_1RG1RF_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0LB_1LE1LD_0RF0LA_---0RB_0LA1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_04 : ~halts (TM_from_str "1RB0LF_0RC1LB_0RD1RE_1RE1LD_1LF0RG_---1LA_1RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_05 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LG0LD_0RA0LF_1RD1RA_1LC---_1LD1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RE1LD_1LB0LC_---0RA_1RG1RF_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_07 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LF1LD_0RE0LE_---1LC_0RB0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_---1LD_1LE0LC_1RA1RG_1RA1RF_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG1LD_1RE0LC_0RB1LE_1RA1RF_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RG1LD_0LE0LC_0RA0RB_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_11 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LC_0LF1LE_0RF0RA_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_12 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LC_0RF0RC_1RB0LE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_13 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LC_1RF1RF_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_14 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RF1LD_0LE0LC_0RB1LE_---0RA_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_15 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0RE_1LF0LE_---1LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_16 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_0RE---_1LE1LF_0LG0LE_0RG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_17 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_0RE0LF_1LF1RG_1LF1LD_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_18 : ~halts (TM_from_str "1RB1RA_0RC1LB_1RD0RG_0LE0RG_0RC1LF_1LF0LE_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_19 : ~halts (TM_from_str "1RB1RA_0RC1LB_1RD1RG_1RE0LF_1LF1LD_0RG1LE_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LF1RE_0RC1LE_1LE0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LG1LE_---0LF_1RD1LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC1LG_0RG0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF1LE_---0LD_0RC0RG_0RC0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_082_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF1LE_1RG0LD_1LG---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
