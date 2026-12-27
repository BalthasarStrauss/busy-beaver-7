(* IND7_135.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 135) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_135_00 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RA0LD_1LE1LD_1LC1RE_---1RG_1RB0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_01 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RA0LD_1LE1LD_1LC1RE_1RG0RB_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_02 : ~halts (TM_from_str "1RB1LF_0LC1LD_---0RD_1LE1RD_1LF0RG_1LA0LB_0LE1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_03 : ~halts (TM_from_str "1RB1LF_0LC1RB_1RA0LD_1LE1LD_1LC1RE_---1RG_1LB0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_04 : ~halts (TM_from_str "1RB1LF_0LC1RB_1RA0LD_1LE1LD_1LC1RE_---1RG_1RB0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_05 : ~halts (TM_from_str "1RB1LF_0RC0RG_0LD1RC_1LE0LA_1LA0LF_1LC1LA_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_06 : ~halts (TM_from_str "1RB1LF_0RC0RG_0LD1RC_1LE0LA_1RA0LF_1LC1LA_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_07 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD0LD_1LE1RD_1RG0LA_1LD1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_08 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RB1RD_1RE1RD_0LF1LE_1LG0LA_1RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RB1LC_1RE1RD_0LA0RG_0LA1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RB1LC_1RE1RD_0LA1RG_0LA1LF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RB1LC_1RE1RD_0LF0RG_0LA1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RB1LC_1RE1RD_0LF1RG_0LA1LF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RG1RD_0LE1RD_1RE1LA_0LC0LF_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_14 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RD1RC_0LE0RB_1RG0LA_0LD0LF_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_15 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0LC1RC_0RA0LF_1LA0LG_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_16 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0LC1RC_1LA0LE_1LA0LG_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_17 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0LC1RC_1LA0LF_1LA0LG_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_18 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0LD1RC_0RA0LF_1LA0LG_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_19 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0LD1RC_1LA0LE_1LA0LG_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_20 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0LD1RC_1LA0LF_1LA0LG_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_21 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RD0LC_0RB0RG_0LA---_0LB0LF_1RG1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_22 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RG1RD_0LE1RD_1RE1LA_0LC0LF_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_23 : ~halts (TM_from_str "1RB1LF_1RC0RE_0LD1LC_1LA0LE_0RG1LD_1RC1RF_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_135_24 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD0RD_0RE1RD_0LE1LA_---0LG_1RC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
