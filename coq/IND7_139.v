(* IND7_139.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 139) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_139_00 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LF0LD_1RE1LC_1LA0RG_1RE---_0RE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_01 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LF0LD_1RE1LC_1RA0RG_1RE---_0RE0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_02 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LF0LD_1RE1LC_1RA0RG_1RE---_0RE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_03 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LG0LD_1RE1LC_1LF0RF_0RE1RA_1RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_04 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RD0LD_0RE1LF_0LF0RA_1LA1LG_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_05 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_0LE1LG_0RF---_1LA0RA_0LE1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_06 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_0LE1LG_0RF---_1LA0RA_0LF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_07 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_0LE1LG_0RF---_1LA0RA_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_08 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LF_0RE0RA_0LD0LG_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_09 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LF_0RE0RA_0LD1LG_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_10 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LF_0RE0RA_0LD1LG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_11 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LF_0RE0RA_1LA1LG_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_12 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LF_0RE0RA_1RF1LG_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_13 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_---0RA_0LD1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_14 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_---0RA_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_15 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_---0RA_1RG1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_16 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_0LA0RA_1LF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_17 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_0LD0RA_0LE1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_18 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_0RA0LE_0LD1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_19 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_0RA0LE_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_20 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_0RA0LE_1RG1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_21 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_0RC0RA_1LF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_22 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_0RD0RA_0LF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_23 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_1LA0RA_0LE1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_139_24 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE0LD_1LA1LG_0RF---_1LA0RA_0LF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
