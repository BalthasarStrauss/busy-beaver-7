(* BEC7_1864.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1864) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1864_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---1RF_0LC0LG_1RF0RG") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1864_01 : ~halts (TM_from_str "1RB1LD_0RC0RC_0LD---_1RE0LC_1RF1LE_0LG0RF_0RE1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1864_02 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RC_---0LE_1LB1RF_1LG0LF_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1864_03 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA0RC_0RE0LB_---1LF_1RG0LE_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1864_04 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1LC_1LB1LE_0RC1LG_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1864_05 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RG_1LC0LE_0RD---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1864_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0RB1RF_0RE0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0LB1LF_0LE0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1864_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0RB1RF_0RG---_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0LB1LF_0LG---_1RE1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1864_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0RG0RF_0RG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0LG0LF_0LG---_0RA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1864_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_0LF0LG_1RG1LC_1LB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1864_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF1RG_1LA1LG_0LF0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1864_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1LF0LG_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1864_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_0RA0RD") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1864_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1LF0LG_1LA---_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1864_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_0RF0LG_0LB0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1864_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_1RG0RE_1LF0LE_1LA---_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1864_16 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1LG0LE_1LB0LF_0RB1LE_1LE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1864_17 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1LG0LE_1RF0LB_1RC1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1864_18 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_1RE1LE_1RD0LB_1LB0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1864_19 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_---1LC_1LF1RF_1RE0LG_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_---1RC_1RF1LF_1LE0RG_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1864_20 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_---1LC_1LG1RF_0RE0LG_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_---1RC_1RG1LF_0LE0RG_0RF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1864_21 : ~halts (TM_from_str "1RB1LE_0LB1RC_0RD1RB_0LE---_1LA0RF_0RG1RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1LC_0LD1LB_0RE---_1RA0LF_0LG1LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1864_22 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RD1LC_1RE0RD_1LF0LC_---1LA_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1864_23 : ~halts (TM_from_str "1RB1LE_0LC1RF_0LA1RD_1LA1LD_0LD0LG_0RB0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1864_24 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RF_0LA1LF_1LA1LF_1RC0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
