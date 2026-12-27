(* BEC7_740.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 740) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_740_00 : ~halts (TM_from_str "1RB0LA_1RC1RA_0LD1LE_1RE1LA_1RB0RF_0RG1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LA_0RD1RE_1LE1RA_1LB0LF_0LG1LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_740_01 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0LE_0RD1LA_1RF0RE_0RG0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD0RE_0LD1RA_1LF0LE_0LG0LC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_740_02 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RD0LD_1RE1LD_0LF0RE_1RD1LA_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_740_03 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LF1LD_1LE1LC_1RC0LA_1RA1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_740_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_0RA1LG_0RF0LA_0LB1RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_740_05 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RE1RA_1RC1LB_1LD1RF_0LD0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_740_06 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD0RC_1LD0LE_1LB1RF_0LG---_0RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_740_07 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD1RC_1RB0LD_0RG1RF_1LC0RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD1LC_1LB0RD_0LG1LF_1RC0LE_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_740_08 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LF_1RE0LD_0RE0RB_0LG1LC_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_740_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1LE1RG_1RB1RF_0RD0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1RE1LG_1LB1LF_0LD0LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_740_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_1LA1LG_0RB1LF_0RF1RA_0LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_740_11 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF1LD_1RB0LG_0RB1LD_0LA---_1LD1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_740_12 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LA1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_740_13 : ~halts (TM_from_str "1RB0LC_1LC1LE_1RE1LD_1LC0RB_1RA0RF_---1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_1LE1RD_1RC0LB_1LA0LF_---1LG_1LE0LG")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;1;0;0] [0;1;0;0] [1;1;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_740_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0RD_1LB1RE_1RF1RG_0RB1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0LD_1RB1LE_1LF1LG_0LB1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_740_15 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RD0LC_1LE---_1LA0RA_1RB0RG_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0LD0RC_1RE---_1RA0LA_1LB0LG_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_740_16 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1LF0LE_1RF1LD_1RG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_740_17 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RG_1LE1RC_1LB0LE_---0LA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1LD0LG_1RE1LC_1RB0RE_---0RA_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_740_18 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LD1LC_1RA1LE_0LG1LF_1RC0RC_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_740_19 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1LB_0LG1LE_1RF0LE_0RF0RB_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_740_20 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0LD_1LA1LD_0RB1RA_1LG---_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_740_21 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RE1LD_1LA1LF_0RB1RA_0RC0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_740_22 : ~halts (TM_from_str "1RB0LD_1LC0RG_---1LD_1LE0LC_1RF1LA_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_740_23 : ~halts (TM_from_str "1RB0LD_1LC1LA_0LC1LA_1RE0LG_1RF1LE_1RC0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_740_24 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RE1LA_---1LB_1RF0LE_0RF0RG_0LA0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
