(* IND7_089.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 89) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_089_00 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RE0LD_1LB1LD_1RG0RF_---1RE_0LA0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_01 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RE0LD_1LB1LD_1RG0RF_---1RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_02 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RE0LD_1LB1LD_1RG1RF_---0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_03 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD1LG_0LF1LA_1RD1RE_0LD0LC_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_04 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LA0RE_1LA1LB_0RF1RE_0RB0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_05 : ~halts (TM_from_str "1RB0LC_0LA0LE_1LD1LC_1LE1RD_1RF0LC_0RB0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_06 : ~halts (TM_from_str "1RB0LC_0LA0LE_1LD1RC_1RE0LG_---1RF_1RB0RE_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_07 : ~halts (TM_from_str "1RB0LC_0LA0LG_1LD1LC_1LE1RD_1RF0LC_1RB0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_08 : ~halts (TM_from_str "1RB0LC_0LA0RE_0LD0LG_1LA---_1RF1RE_0RB1LF_1LG1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_09 : ~halts (TM_from_str "1RB0LC_0LA0RE_0LD0LG_1LE1LD_1RF1RE_1RB1LF_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_10 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LC_1LA1RD_---1RF_1LG0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_11 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LC_1LA1RD_---1RF_1RG0RE_0LA0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_12 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LC_1LA1RD_---1RF_1RG0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_13 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LC_1LA1RD_0RF1RB_0RG0LD_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_14 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LC_1LA1RD_1RF1RB_0RG1RF_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_15 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LF_1LE1LC_1RB0RA_1LA0LG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_16 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LF_1LE1LC_1RB0RA_1LA0LG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_17 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LF_1LE1LC_1RB0RA_1LA1LG_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_18 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LF_1LE1LC_1RB0RA_1LE0LG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_19 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LF_1LE1LC_1RB0RA_1LE0LG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_20 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LF_1LE1LC_1RB0RA_1LE1LG_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_21 : ~halts (TM_from_str "1RB0LC_0LA0RF_0LD1LA_1LE---_0LF1RG_1RE1LF_1RE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_22 : ~halts (TM_from_str "1RB0LC_0LA0RG_0LD1LA_1LE---_0LF1RG_1RE1LF_1RE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_23 : ~halts (TM_from_str "1RB0LC_0LA1LC_1LD1LA_0LE0LF_1RF---_0RF1RG_0RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_089_24 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD1LC_1LA1RD_---1RF_1LG0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
