(* BEC7_094.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 94) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_094_00 : ~halts (TM_from_str "1RB0LD_0LB1RC_0LD1RA_0LA1LE_1LA0RF_1RE1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1LC_0RD1LA_0RA1RE_1RA0LF_1LE1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_094_01 : ~halts (TM_from_str "1RB0LD_0LC1RC_1LA0RC_0LF1LE_1RF0LG_1LA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_094_02 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RC_1RA1RE_0RF1LG_1LG0RE_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LC_1LA1LE_0LF1RG_1RG0LE_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_094_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RF_0RE0LA_1RD1LC_1RC1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LF_0LE0RA_1LD1RC_1LC1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_094_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_1RC0RF_0LG---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_1LC0LF_0RG---_1LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_094_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_0LG1LC_0LF1RA_1RC1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_0RG1RC_0RF1LA_1LC1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=111 *)
Lemma bec7_094_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD1LF_1LE1LF_1LA1LD_1RG0RA_---1RB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E F (@nil Sym) (@nil Sym) [1;1;0] [1;1;1] [1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_094_07 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1RD0LF_1LG1LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_094_08 : ~halts (TM_from_str "1RB0LE_0LC1LE_1LD1RC_---1LA_0LF1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_094_09 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RG_0RE1RG_1LF0LA_1LA0LA_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LG_0LE1LG_1RF0RA_1RA0RA_0LD1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1011 *)
Lemma bec7_094_10 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RF_0LA1LD_1LA1LD_0RD1RG_0RB---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D F (@nil Sym) (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;0;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_094_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LF_1LA1RC_1LD0LA_1RB0RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RF_1RA1LC_1RD0RA_1LB0LB_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_094_12 : ~halts (TM_from_str "1RB0LE_1LC0LG_1LD1LB_1RA---_1RF0LE_0RF1RB_1LC0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_094_13 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_0RE1LF_0LF1LG_1RA0RA_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_094_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1LD_0LE0LG_1LA1LE_0RB1RF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_094_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1LE1LF_1LA0LG_0RB1RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_094_16 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RE0LD_0LB1LA_0LG1RF_1LC0RF_---1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_094_17 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_0RA---_1LF1LA_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_094_18 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RD1LC_0RD1LA_1LF1LA_1RG---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_094_19 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RD0LC_1RE1RA_1LG0RF_1RD1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_0LD0RC_1LE1LA_1RG0LF_1LD1RC_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_094_20 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LB_---0RB_1LF1RE_1RG0LF_0RG1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_094_21 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_1LA0RC_0LA1LD_1RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1LC_1RA0LC_0RA1RD_1LG0RB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_094_22 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1RC_1LA0RC_0LA1LF_1LA0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1LC_1RA0LC_0RA1RF_1RA0LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_094_23 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RB_1LE1RC_1RF0RB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LB_1RE1LC_1LF0LB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_094_24 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RA0LA_0RF1LF_1RG1LB_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
