(* IND7_076.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 76) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_076_00 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RG_0RE0LE_1RC1LF_1LF0LD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_01 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RG_1LD0LE_0RF0LF_1RC1LD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_02 : ~halts (TM_from_str "1RB---_1LC0RE_1LG1LD_1LA0LC_1RF1RE_1RB1LF_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1LF_1RC1RD_0LE0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_04 : ~halts (TM_from_str "1RB0LE_0RC1LB_0LC1RD_1LE0RF_---1LA_1RG1RF_1RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_05 : ~halts (TM_from_str "1RB0LF_0LC---_1LF0RD_1RE1RD_1RC1LE_1LG1LA_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_06 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LB0RD_1RE1LD_1LF0RG_---1LA_1RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_07 : ~halts (TM_from_str "1RB0LF_0RC1RB_0RD1LE_1LE0LG_1LF---_1RD0RB_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_08 : ~halts (TM_from_str "1RB0LG_0LC---_0RD1LC_1LG0RE_1RF1RE_1RD1LF_1LC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_09 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LE1LD_0LA1RA_1RC1LG_0LF0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RF0LD_1LE1RG_0LC0LD_0RA---_0RD1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_1LE1RG_0LC0LD_1LA---_0RD1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_12 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD0LD_1LE1LB_1RA1RF_---1RD_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_13 : ~halts (TM_from_str "1RB0RF_0RC1LB_1LD0RF_1LD0LE_1LB0LG_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_14 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RC_1RE0LE_1LF1LE_0RA1LB_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_15 : ~halts (TM_from_str "1RB1LA_0LC0RF_1RE1LD_1RE0LG_0RB1LE_1RA1RF_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_16 : ~halts (TM_from_str "1RB1LA_0RC1LC_1RD0LB_0RE0RF_1LA1RF_1RE1RG_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_17 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LA1LD_1LE0LC_0RB1LE_---1RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_18 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LD1LD_0LE1LG_0RA0RC_1RA1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_19 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE1LD_1LE0LC_0RB1LG_1RA1RF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_20 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE1LD_1LE0LC_0RB1LG_1RA1RF_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_21 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG1LD_1LE0LC_0RB1LE_1RA1RF_1RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_22 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1RE0LC_1LF1RE_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_23 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RD1LD_1LE0LC_0LF---_0RA0RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_076_24 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LE1LD_1RE0LC_0RB1LF_---1LE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
