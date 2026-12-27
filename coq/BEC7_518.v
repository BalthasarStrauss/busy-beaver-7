(* BEC7_518.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 518) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_518_00 : ~halts (TM_from_str "1RB0LC_1RC0RB_0LD1LE_1RA1LE_1LF1LC_0LG---_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_518_01 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1LF0LE_1RE1LD_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_518_02 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LF1RD_1LA1LD_0RC0RE_0LG1RA_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_518_03 : ~halts (TM_from_str "1RB0LD_0LC1RF_---1LD_1LE0LA_1RB1LG_0RG0RE_0RF1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_518_04 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1LF_1LA0LC_0RB1RA_1LG---_0LD0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_518_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0LD_1LA1LG_0RB1RA_1RC---_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_518_06 : ~halts (TM_from_str "1RB0LD_1LC1RA_1LA1RC_---1LE_0LF1LB_1RG0LE_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_518_07 : ~halts (TM_from_str "1RB0LD_1RC---_1RD1LC_1LE1LA_1RF1RC_1RG0LF_0RG0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_518_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_1RE1LD_1LC0LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_518_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA---_1LE1LD_1RF0LE_0RF0RB_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_518_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0RC_1RB1LE_1LF0LF_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_518_11 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RG_0LF1LE_1LA---_1LB0RA_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_518_12 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RG_0LA1RE_1LF0LA_---1LC_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LG_0RA1LE_1RF0RA_---1RC_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_518_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RG_1LD1RE_1LF0LA_---1LC_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LG_1RD1LE_1RF0RA_---1RC_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_518_14 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD---_0LA1LE_1LA0RF_1RE1RF_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_0RD---_0RA1RE_1RA0LF_1LE1LF_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_518_15 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RF1LD_1RD1LA_0LF0LG_1RG---_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_518_16 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_1LF0LF_1RA0RG_1LD---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_518_17 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0RB_1LE0LA_0LG1LF_1LB1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD0LB_1RE0RA_0RG1RF_1RB1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_518_18 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LD1LC_1RA0RA_0LF1RA_0LG0LD_1RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_518_19 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1LD_0LE1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_518_20 : ~halts (TM_from_str "1RB0LE_1LC1LB_0RC0RD_1LA1RD_1LF1LE_0LG---_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_518_21 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RE0LD_0LB1LA_0LG1RF_1LC0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_518_22 : ~halts (TM_from_str "1RB0LE_1LC1RA_---1LD_0LE1LC_0LF1LA_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_518_23 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RG1LA_1LA0RD_0LF1LC_1LC---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_518_24 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RA0LA_1RF1LF_1RG1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
