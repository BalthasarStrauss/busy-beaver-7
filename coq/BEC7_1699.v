(* BEC7_1699.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1699) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1699_00 : ~halts (TM_from_str "1RB0LA_1RC1LA_1LB0LD_1RE0RD_1RF1RD_0LB1RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RA_1RB0RD_1LE0LD_1LF1LD_0RB1LG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1699_01 : ~halts (TM_from_str "1RB0LA_1RC1RG_0LD1LE_1RE1LA_1RB0RF_0RG1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_0RD1RE_1LE1RA_1LB0LF_0LG1LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1699_02 : ~halts (TM_from_str "1RB0LB_0RC1RD_0RD---_1RE0RA_1LF1LE_1RB1LG_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LD_0LD---_1LE0LA_1RF1RE_1LB1RG_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1699_03 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LF1LD_0LE0RG_1LC0LA_1RA1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1699_04 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD1LC_0LE0RD_1RC1LA_0LG1LB_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1699_05 : ~halts (TM_from_str "1RB0LB_1RC0RD_0LC1LA_1RD1RE_1LF0RG_1LC0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LD_0RC1RA_1LD1LE_1RF0LG_1RC0LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1699_06 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RC_1LE0RG_0LA1LF_0LD1LE_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1699_07 : ~halts (TM_from_str "1RB0LC_0RC0LE_0LD0RC_0RE1LF_1RC1LG_1LA---_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1699_08 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD1LA_1RE---_1RF0RA_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD1RA_1LE---_1LF0LA_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1699_09 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RF_1LE---_1RB0LE_0RG1RA_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD1LF_1RE---_1LB0RE_0LG1LA_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1699_10 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RF_1LE0RE_1RB0LE_0RD1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD1LF_1RE0LE_1LB0RE_0LD1LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1699_11 : ~halts (TM_from_str "1RB0LC_1LA0LF_0LD0RG_1RE---_1LF1RG_0LB1RA_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RF_0RD0LG_1LE---_1RF1LG_0RB1LA_0LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1699_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD1LB_1RE0RC_0LG1RA_---1RC_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0LD1RB_1LE0LC_0RG1LA_---1LC_0RE1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1699_13 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RD0LD_1LE0RD_0LF1LE_1RC1LG_---1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1699_14 : ~halts (TM_from_str "1RB0LC_1LC1LG_---1LD_1LE0LA_0LF1RA_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1699_15 : ~halts (TM_from_str "1RB0LC_1RC---_0LA0RD_1LE0RF_1LC1RF_0RE1RG_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_0RA0LD_1RE0LF_1RC1LF_0LE1LG_0LE0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1699_16 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0RA_0LE1LG_1LA1LE_1LA0RF_1RE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1699_17 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LC1RD_1LA0RE_1RF0RG_1LF1LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LA_0RC1LD_1RA0LE_1LF0LG_1RF1RC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1699_18 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_0LG---_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_0RG---_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1699_19 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RC1RF_1RB---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LC1LF_1LB---_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1699_20 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA0LD_1RE---_1LF1LC_1RG0LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1699_21 : ~halts (TM_from_str "1RB0LE_0LC1RD_---0RD_1LA0RD_0LG1LF_1RG0LB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1699_22 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RA_1LE---_1LA1LF_0LA0LD_0RB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1699_23 : ~halts (TM_from_str "1RB0LE_1LC0LB_0RD1LB_1RE1RD_1LC0RF_0RA0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RB_0LD1RB_1LE1LD_1RC0LF_0LA0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1699_24 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LC_1LE0LA_1LA1LD_0RB0RG_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
