(* BEC7_849.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 849) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_849_00 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LE---_0RB1LG_1RA1LF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_849_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RB1LD_0LE1LC_1LF1LC_0RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_849_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1RG_1LB0RF_1LB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1LG_1RB0LF_1RB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_849_03 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LD1RB_0LG0LE_0LF---_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_849_04 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RA1LD_1LG0LF_1LF0LD_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_849_05 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RD1LD_0LE0LF_1RA1LE_1LG0LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_849_06 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RF1LD_0LE---_1RA1LE_0LG1LF_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_849_07 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RD1LB_1RB0LE_1LF---_1RG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_849_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE0LF_1RB1LB_1LG0LG_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_849_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0RD_1LF0LE_1LD1LC_1LG1LD_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_849_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0LD_1LE0LA_0LC1LF_1LE0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_849_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RA1LC_1LG0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_849_12 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LG1LD_1LE0LE_0RF1LE_---0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_849_13 : ~halts (TM_from_str "1RB0RA_1LC1RD_1RB1LC_---1RE_1RB0LF_1RA1LG_1LF1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_849_14 : ~halts (TM_from_str "1RB0RA_1LC1RE_0RE1LD_0LC0LG_0LF0LC_1RA1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_849_15 : ~halts (TM_from_str "1RB0RA_1LC1RF_---0LD_1LE1LF_1RA1LG_0LC0RA_1LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_849_16 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LC_1RG1RE_0LF0LB_0LB0LG_1RA1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_849_17 : ~halts (TM_from_str "1RB0RA_1RC0LD_1RD0RE_1LE0LF_1RA1LD_1LE0LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_849_18 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1LE_0LC0RA_1LC0LF_1LE0LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_849_19 : ~halts (TM_from_str "1RB0RA_1RC1LE_0LD0RA_1LA1LD_1LB1RF_1LG0LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_849_20 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0LG_1LF1LE_---0LC_0RC1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_849_21 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0LD_1RA1LC_1LG1LF_---0LE_1LB0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_849_22 : ~halts (TM_from_str "1RB0RA_1RC1RE_1RD1RG_1LB1LD_1RA1LF_1LE0LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_849_23 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LD1LC_1RE---_1RA0RF_1LG1LF_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_849_24 : ~halts (TM_from_str "1RB0RB_0LC0RE_0RD1LC_1RA0LB_0RF1RA_1RG---_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LE_0LD1RC_1LA0RB_0LF1LA_1LG---_1LD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.
