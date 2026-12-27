(* IND7_121.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 121) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_121_00 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LF1LD_1LG0RA_0LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_01 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LF1LD_1LG0RC_0LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_02 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LF1LD_1LG0RC_0LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_03 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LG1LD_---0RA_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_04 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LG1LD_---0RA_1RE1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_05 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LG1LD_---0RC_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_06 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LG1LD_---0RC_1RE1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_07 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LG1LD_---1RE_1LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_08 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LG1LD_---1RE_1LB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_09 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LG1LD_0LA0RA_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_10 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LG1LD_0LA0RC_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_11 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LG1LD_0LC0RA_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_12 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LG1LD_0LC0RC_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_13 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LG1LD_1RB0RF_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_14 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RG0LE_0LF1RE_1LB1LD_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_15 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RG0LE_0LF1RE_1LB1LD_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_16 : ~halts (TM_from_str "1RB1LA_0LB0RC_1RD1RC_0LE1LA_---0LF_1LG1LE_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_17 : ~halts (TM_from_str "1RB1LA_0LC0RC_1RD1RC_0LE1LA_1LG0LF_---1LE_0LA0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_18 : ~halts (TM_from_str "1RB1LA_0LC0RC_1RD1RC_0LE1LA_1LG0LF_---1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_19 : ~halts (TM_from_str "1RB1LA_0LC0RC_1RD1RC_0LE1LA_1LG0LF_---1LE_1LC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_20 : ~halts (TM_from_str "1RB1LA_0LC0RC_1RD1RC_0LE1LA_1LG0LF_---1LE_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_21 : ~halts (TM_from_str "1RB1LA_0LC0RC_1RD1RC_0LE1LA_1RG0LF_---1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_22 : ~halts (TM_from_str "1RB1LA_0LC0RC_1RD1RC_0LE1LA_1RG0LF_---1LE_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_23 : ~halts (TM_from_str "1RB1LA_0LC0RD_0LE1LA_1RC1RD_---0LF_1LG1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_121_24 : ~halts (TM_from_str "1RB1LA_0LC0RD_1LD1LC_1RE1RD_0LF1LA_---0LG_1LC1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.
