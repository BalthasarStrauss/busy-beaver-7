(* BEC7_479.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 479) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_479_00 : ~halts (TM_from_str "1RB1LE_1LC1LF_0RC0LD_0LE1LB_1LA0RC_---1RG_1RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_479_01 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LE1RD_1LG1RF_0LA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_479_02 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LD_1RF1RF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_479_03 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0RC_1LE1RC_0LF---_1LA1LG_1RF0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_479_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LE_0LD0RF_0RG1LB_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_479_05 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE1LD_1RA0LA_1LE1LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_479_06 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LE1LD_1LA1LD_1RB0RE_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_479_07 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_0LE1LG_1RC1LE_1LA---_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_479_08 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_0LE1LG_1RC1LE_1RB1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_479_09 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE0LG_0LF1LD_1LA0RD_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_479_10 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LG_0LE---_0LG0LF_1LA0LA_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_479_11 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD---_1LE0LD_1RF1LD_0LG0RF_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_479_12 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1RF_1LE0RA_1RB0LE_---1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1LF_1RE0LA_1LB0RE_---1LG_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_479_13 : ~halts (TM_from_str "1RB1LF_1LC1LE_0LF0LD_1LA0RA_---1LB_1RG0LC_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C G A [1] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_479_14 : ~halts (TM_from_str "1RB1LF_1LC1LG_1RD1LC_1RE0RD_1LA0RE_1LF0LB_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_479_15 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_---1RF_0RB0RG_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_---1LF_0LB0LG_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_479_16 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RB_---0LE_1LG1RF_1LA0LF_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_479_17 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD1RB_1RE1LG_1LF---_1LA0LF_0LG1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_479_18 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD1LC_0LB0RD_1LC0LF_1LG0LA_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_479_19 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RC_0LB1RF_0LA1LF_1LG1LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_479_20 : ~halts (TM_from_str "1RB1LG_0LC0LD_1RD1LC_1RE0RD_1RF0RB_1LG---_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_479_21 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0RB0LE_0LF1RG_1RD---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_479_22 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_0LE0LG_1RA---_1RB1LF_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_479_23 : ~halts (TM_from_str "1RB1LG_0LC1RF_---0LD_1LE1LD_1RB0LA_1LE0RF_1LD0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_479_24 : ~halts (TM_from_str "1RB1LG_0RC0RA_0LD0RB_0LE0LF_1LA1LC_---0RC_0LA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.
