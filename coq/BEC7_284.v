(* BEC7_284.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 284) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_284_00 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_0RA1RE_1LF1RE_0LD0LF_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LG_0LA1LE_1RF1LE_0RD0RF_1RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_284_01 : ~halts (TM_from_str "1RB1RC_0RC1RB_1LD0RF_1LE---_1RG0LF_0RB0LE_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LB_1RD0LF_1RE---_1LG0RF_0LB0RE_1LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_284_02 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD1RA_1LE0RE_1LF0RF_1LB0LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_0LD1LA_1RE0LE_1RF0LF_1RB0RF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_284_03 : ~halts (TM_from_str "1RB1RC_1LC0RB_0RD1RC_1LE1RG_1LF---_1LA0LF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LB_0LD1LC_1RE1LG_1RF---_1RA0RF_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_284_04 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RA1LD_1RA1RE_1LF0RE_0LF0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0LA1RD_1LA1LE_1RF0LE_0RF0RC_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_284_05 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LB0LD_0LG0RA_1RB0RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_1LE0RD_1RB0RD_0RG0LA_1LB0LE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_284_06 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0RD_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1LD0LD_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_284_07 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LC_1RE0RG_0RF0LA_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RC_1LE0LG_0LF0RA_1RB0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_284_08 : ~halts (TM_from_str "1RB1RD_0LC1RD_0LC1LA_0RE0RG_0RF1RE_1LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1LD_0RC1RA_0LE0LG_0LF1LE_1RG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_284_09 : ~halts (TM_from_str "1RB1RD_1LC---_1RA1LB_0RA0LE_0LF1LF_1RG0LF_0RG1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_284_10 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_0RG0RE_---0RF_1LD1RE_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_0LG0LE_---0LF_1RD1LE_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_284_11 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RA1LC_0RF0RE_0LD1RE_1RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_1LA1RC_0LF0LE_0RD1LE_1LG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_284_12 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LC1LA_1LC0RE_0RD---_1LG1RF_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0RC1RA_1RC0LE_0LD---_1RG1LF_1LB0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_284_13 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0RF_1RG1LE_1RC0LE_1RA0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD0LF_1LG1RE_1LC0RE_1LA0LE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_284_14 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LA0RE_0RG0LE_1RA1LF_1RC0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_1RA0LE_0LG0RE_1LA1RF_1LC0RF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_284_15 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD---_1LE0RD_0LE1LA_0RG1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0RD---_1RE0LD_0RE1RA_0LG1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_284_16 : ~halts (TM_from_str "1RB1RD_1RC1RF_0RD0LG_1LE0RD_0LE1LA_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0LD0RG_1RE0LD_0RE1RA_0LG---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_284_17 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RD1LC_1RA0RA_1RF1RA_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0RC_1LD1RC_1LA0LA_1LF1LA_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_284_18 : ~halts (TM_from_str "1RB1RE_0LC0RB_1RE1LD_0RA0LF_1RB1LE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_284_19 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LA0RD_1RC---_1LF1RE_0LG0LF_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RC_1RA0LD_1LC---_1RF1LE_0RG0RF_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_284_20 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD---_0LA1RD_1LF0RE_0LF1LA_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD---_0RA1LD_1RF0LE_0RF1RA_0LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_284_21 : ~halts (TM_from_str "1RB1RE_1LC0LG_0LE0LD_1LB1LB_1RF0LE_0RF0RA_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_284_22 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RA0LD_0LC1LB_0LG1RF_0RG---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LA0RD_0RC1RB_0RG1LF_0LG---_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_284_23 : ~halts (TM_from_str "1RB1RE_1LC1RA_---1LD_1RA1RF_0RA0RF_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_---1RD_1LA1LF_0LA0LF_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_284_24 : ~halts (TM_from_str "1RB1RE_1LC1RA_---1LD_1RA1RF_0RA1LD_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_---1RD_1LA1LF_0LA1RD_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.
