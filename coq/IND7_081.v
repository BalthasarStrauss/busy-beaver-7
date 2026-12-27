(* IND7_081.v — 22 machine-checked axiom-free BB(7) Inductive72 proofs (shard 81) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_081_00 : ~halts (TM_from_str "1RB---_1LC0RF_0LA1LD_1LE0LC_0RB0RC_1RG1RF_1RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_01 : ~halts (TM_from_str "1RB0LC_1LA1LG_0RD1RB_1RE1LD_1LB0RF_1RD1RF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1LC_1LE0RG_---1LA_0RD1LF_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_03 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LF0RD_1RE1RD_1RC1LE_---1LA_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_04 : ~halts (TM_from_str "1RB1LA_0LC0RF_0RC1LD_1RE0LG_0RB1LE_1RA1RF_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_---1LD_1LE0LC_0RF1RG_1RA1RF_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG1LD_1LE0LC_0LF---_1RA1RF_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LF1LD_0LE0LC_1LC---_0RA0RE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_08 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF1LD_0LE0LC_0RB1LE_0RG---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_09 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1LE_---0LC_1RF1LD_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_10 : ~halts (TM_from_str "1RB1LB_1LC0LD_0RE0RD_---1LB_1LA0RF_1RG1RF_1RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_11 : ~halts (TM_from_str "1RB1LB_1LC0LG_0RD1LC_1LA0RE_1RF1RE_1RD1LF_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_12 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD0RE_0LB1LF_1RA1RE_1RC0LG_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_13 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_1LD1LE_0RF0LG_0LD1RC_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_14 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_0RE0LF_---0RF_1RC0LG_0RC0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_15 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LF1RE_0RC1LE_1LE0LG_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_16 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LE1RD_---1LF_1LG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_17 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE0RA_---1LF_1LG0LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE1RD_---1LF_1LG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_19 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA1LC_1LB0RE_1RF1RE_1RD1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_20 : ~halts (TM_from_str "1RB1RD_1LC1LG_0RA1LC_1LB0RE_1RF1RE_1RD1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_081_21 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LE_0RF0LC_1LD0RA_---0RG_1RE1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.
