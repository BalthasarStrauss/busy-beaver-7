(* BEC7_1644.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1644) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1644_00 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1LD_1LA1LF_0RG1RA_0LA---_1RC0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C E G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1644_01 : ~halts (TM_from_str "1RB0LC_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LA1LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1644_02 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LD0LC_0LE0RG_1LF---_1LA1LF_0RD0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1644_03 : ~halts (TM_from_str "1RB0LC_0RC0RB_1RD0RC_0LE1LG_1RA0LF_1LC0LA_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1644_04 : ~halts (TM_from_str "1RB0LC_1LC---_1LE0LD_0LB0RD_1RF1LE_0LG0RF_1RE1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_1644_05 : ~halts (TM_from_str "1RB0LC_1LC0LE_0LG1LD_0RB1RE_0RF0RE_1RD---_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RE_0RG1RD_0LB1LE_0LF0LE_1LD---_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D G G [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1644_06 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RE0LD_0LC1LB_1RA0RF_1RG1RC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LE0RD_0RC1RB_1LA0LF_1LG1LC_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1644_07 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RF0RB_0RE---_0RB0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1LF0LB_0LE---_0LB0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1644_08 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RG_1LF0LE_0LG0LD_1RC0LD_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat D G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1644_09 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LD0RF_1LB0LE_1LG0LD_0RC0RA_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1644_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD0RA_1LE1RD_1LB0LE_0RA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD0LA_1RE1LD_1RB0RE_0LA1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1644_11 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RG1LD_1LA0RF_0RB1RA_0LA1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1644_12 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD---_1LA0RE_1RF0RE_1LF1LG_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD---_1RA0LE_1LF0LE_1RF1RG_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1644_13 : ~halts (TM_from_str "1RB0LD_1LB1LC_1LA1RC_0LE1LD_1LF---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1644_14 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LD1LB_1RE0LC_1RB0RF_0RE0RG_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1644_15 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LA0LD_1LA1LF_0RB1RA_1LA1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1644_16 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1RC_1LA0LD_1RF0LB_1RB0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1LC_1RA0RD_1LF0RB_1LB0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1644_17 : ~halts (TM_from_str "1RB0LD_1LC0RG_0RD1RC_1LE1RA_1LF---_1RC0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0LD1LC_1RE1LA_1RF---_1LC0RF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1644_18 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_0LE1LA_1LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1644_19 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD1LC_0LF1LE_---0LD_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1644_20 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RG_1LE0RD_0LB1LE_0LA0LC_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1644_21 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LA0RC_1LF1RE_1RF---_1LB0LA_1LD0RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1644_22 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RC_0LF1LE_1RF1LG_1LA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1644_23 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LD---_1LA1LD_1RF0RF_1LG0RE_0LF0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1644_24 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1LD_0LE---_1LF0LE_1LG1LC_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.
