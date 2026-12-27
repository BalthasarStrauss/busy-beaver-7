(* BEC7_1335.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1335) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1335_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RD1RC_1LE1RA_1LF0RG_1RC0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0LD1LC_1RE1LA_1RF0LG_1LC0RF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1335_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LC_1LA1LG_0RB1LF_1RF1RA_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_1335_02 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RD0LC_0LE1RF_1LC0RB_1RG---_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LD0RC_0RE1LF_1RC0LB_1LG---_1RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1335_03 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LE1RA_0LA0RB_1LA0RF_1RE1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_1RE1LA_0RA0LB_1RA0LF_1LE1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1335_04 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RF1LA_1LE1LD_1LC---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1335_05 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA0RC_0LF1LE_1RF0LG_1LA1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1335_06 : ~halts (TM_from_str "1RB0LD_1LC1RD_---1LA_0LE1LD_1RF1LE_0RG0RF_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1335_07 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_1RG1LE_1LA---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1335_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RC_1RE0LF_0RF1RE_0LG1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1335_09 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0RC_1LA0LE_0RC0LF_0RA1LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1335_10 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD---_1LE0RD_0LB1LE_1LE1LG_0RB0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1335_11 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1RF_1LA0RG_0LA1LD_1RB---_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD1LF_1RA0LG_0RA1RD_1LB---_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1335_12 : ~halts (TM_from_str "1RB0LE_0LC0RA_1RA0RD_1RE---_1RF0RD_1LG1RD_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LA_1LA0LD_1LE---_1LF0LD_1RG1LD_1RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1335_13 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1RD0LF_0LG1LE_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1335_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1RE1LG_1LA1LE_0RB1RA_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1335_15 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB1LG_1LA0RG_0RB1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1335_16 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RD1LC_0LC1RA_1LA0LF_---1LA_0RB1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1335_17 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RD_0LA0RC_0LF1LF_0LG1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1335_18 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD1RA_1LE---_1LA1LG_0RB1LG_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1335_19 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LF_1LA1RC_1LD0LE_1RD0RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RF_1RA1LC_1RD0RE_1LD0LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1335_20 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RB_1LE---_1LF1RE_1LG0LF_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LB_1RE---_1RF1LE_1RG0RF_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1335_21 : ~halts (TM_from_str "1RB0LE_0RC1LG_0LD1RA_1LA1LB_1RF1LE_0LC0RF_---1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1335_22 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RB_0LD1LA_1RF1RC_1RG---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LB_0RD1RA_1LF1LC_1LG---_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1335_23 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD1LB_0RD0RA_1LF---_0LG0LE_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1335_24 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_1LE0LG_1LA0RD_0RB1LA_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
