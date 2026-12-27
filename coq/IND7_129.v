(* IND7_129.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 129) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_129_00 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RE1LD_1RB0RF_0RD1RE_0RC1RG_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_01 : ~halts (TM_from_str "1RB1LB_0LC1LB_1RE0LD_1LA0LE_0RF1LC_---0RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_02 : ~halts (TM_from_str "1RB1LB_0LC1LG_1RD1LC_0LF0RE_0RB1RE_---0LA_1LC1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_03 : ~halts (TM_from_str "1RB1LB_1LA0LC_1RF0LD_1LE1LD_1LC1RE_0RB0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_04 : ~halts (TM_from_str "1RB1LB_1LC0RA_1LE1LD_0LC0LB_1RF0LG_0LA1RE_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_05 : ~halts (TM_from_str "1RB1LB_1LC1LB_1LD1RC_1RE0LA_---0RF_1RG1RE_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_06 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LA1RD_---0RB_0RF1RE_0LF1LG_0LD0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_07 : ~halts (TM_from_str "1RB1LB_1RC0RE_0LD1LC_1LA0LE_0RF1LD_---0RG_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_08 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA1LE_1RF1RA_0LC1RB_---1RG_0RF0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_09 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LF_0RE---_1RE1RB_1LG1LF_0LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_10 : ~halts (TM_from_str "1RB1LC_0LA1LD_1RC1LB_0LE0LD_1RF0LC_0RG---_1RF0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_11 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0LC_0LE1RG_1RF---_0RE0RB_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_12 : ~halts (TM_from_str "1RB1LC_0LA1LE_1LD1LA_1LE---_1RE0RF_0RG0LD_0LB0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_13 : ~halts (TM_from_str "1RB1LC_0LA1RB_0LD0LC_0LE0LG_0RF---_1RE1LA_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_14 : ~halts (TM_from_str "1RB1LC_0LA1RB_0LD0LC_0LE0LG_0RF---_1RE1RB_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_15 : ~halts (TM_from_str "1RB1LC_0LA1RB_0LD0LC_0LE1RG_1RF---_0RE1LB_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_16 : ~halts (TM_from_str "1RB1LC_0LA1RB_0LD0LC_0LE1RG_1RF---_0RE1RB_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_17 : ~halts (TM_from_str "1RB1LC_0LA1RB_0LD0LC_1RE0LG_0RF---_1RE1LA_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_18 : ~halts (TM_from_str "1RB1LC_0LA1RB_0LD0LC_1RE0LG_0RF---_1RE1RB_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_19 : ~halts (TM_from_str "1RB1LC_0LA1RB_1RD0LF_---0RE_1LA1RD_1LG1LF_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_20 : ~halts (TM_from_str "1RB1LC_0LC0RC_0RG0LD_1LE0LA_0LF---_1LA0RD_1RF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_21 : ~halts (TM_from_str "1RB1LC_0LC0RC_0RG1LD_0LE0LA_0LF---_1LA0RD_1RG1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_22 : ~halts (TM_from_str "1RB1LC_0LC0RF_1RD1RC_0LE1LD_1LA0LF_0RG1LE_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_23 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD---_1LE1RD_0LD0LF_1LA1LF_0RE1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_129_24 : ~halts (TM_from_str "1RB1LC_1LA0LC_1RD0LF_0RB0RE_---1RD_1LG1LF_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
