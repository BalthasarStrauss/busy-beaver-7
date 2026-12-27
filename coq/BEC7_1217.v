(* BEC7_1217.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1217) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1217_00 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LB_1LE0LC_1LF1LC_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1217_01 : ~halts (TM_from_str "1RB0RA_1LB1LC_0LD0RG_1LE0LC_1RF1LC_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1217_02 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LC_1LE1LC_1LF1RG_1RE---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1RD0RC_1RE1RC_1RF1LG_1LE---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1217_03 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB0LB_1RA1LE_1LG0RE_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1217_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1RD_0LE1LD_0RB1LE_1RA---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1217_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1LB---_1LF0LG_1RA1LF_0LD0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1217_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF0RD_1LB1LE_0LD---_1RA1LF_0LB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1217_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE0LG_0RB1LE_1LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1217_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_0LE---_0RB1LF_---1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1217_09 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF0LD_1LE0LG_0LB---_1RA1LC_1RA0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1217_10 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RE1LD_1LC0LG_---0LF_1RA1LF_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1217_11 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF0LD_0LE1RB_1RC---_1RA1LC_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1217_12 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RF0LD_1LE0RF_1LC0LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1217_13 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RG1RD_0LB0RE_0LD0RC_1LD1LB_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1217_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0RD_1LF0LE_1LD1LC_1LG1LD_0RB1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1217_15 : ~halts (TM_from_str "1RB0RA_1LC1RA_---1LD_1RC0LE_1LF0LD_1RG1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1217_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LB_1LE0LE_1LF0LG_1RA1LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1217_17 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG0RD_1LB1LE_0LF---_1LG0LD_1RA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1217_18 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LE1LG_1RF1LC_0LC0RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1217_19 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD1LF_---1LE_0LF0LB_1RA1LG_1LF1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1217_20 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD---_1RE1LD_1RG1LF_1LE0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=01 *)
Lemma bec7_1217_21 : ~halts (TM_from_str "1RB0RA_1RC1LE_0LD0RA_1LA1LD_1LB1RF_1LE0LG_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1217_22 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0RA_0RD0LE_0LF1LC_1LB0RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=01 *)
Lemma bec7_1217_23 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_0LE1LD_0LF---_1LG0LF_1LB1RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1217_24 : ~halts (TM_from_str "1RB0RB_0LC0RB_1RA1LD_0LE1LD_0RB0LF_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
