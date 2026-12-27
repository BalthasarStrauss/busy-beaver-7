(* BEC7_306.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 306) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_306_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0RE_1LA0RA_---0RF_1LD0LD_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0LE_1RA0LA_---0LF_1RD0RD_0LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_306_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0RC_1RB1RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0LC_1LB1LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_306_02 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RD1RC_1LE1RF_1LA---_1LA0RG_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_0LD1LC_1RE1LF_1RA---_1RA0LG_0LF0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_306_03 : ~halts (TM_from_str "1RB0LA_1RC1LE_1LD0RD_---1LA_0LD0LF_1RG0RF_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RE_1RD0LD_---1RA_0RD0RF_1LG0LF_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_306_04 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LF1RD_1LE1RD_---1LA_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_306_05 : ~halts (TM_from_str "1RB0LB_0LC1LE_1LD1LC_1RE0LC_0LA0RF_0RE1RG_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_306_06 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD0RB_0LE0RD_0LA1LF_1LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_306_07 : ~halts (TM_from_str "1RB0LB_1LC1RB_1LD0LC_0RE0LE_0RF1RE_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LB_1RD0RC_0LE0RE_0LF1LE_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_306_08 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD1LC_1RE0RD_0LF1LA_1LB1LD_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_306_09 : ~halts (TM_from_str "1RB0LB_1RC0RE_1RD0RC_1LB0RG_1LF1RE_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_1LD0LC_1RB0LG_1RF1LE_0RA0RF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_306_10 : ~halts (TM_from_str "1RB0LB_1RC1RD_0LA0RC_1LD1LE_0RF1LG_---0LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_306_11 : ~halts (TM_from_str "1RB0LB_1RC1RF_0RD---_1RE0RC_1RF1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LF_0LD---_1LE0LC_1LF1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_306_12 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1LC_1LE0LF_1LA0LF_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_306_13 : ~halts (TM_from_str "1RB0LC_1LA1RB_0RD0RF_1LE1RG_0LB0LE_0RD---_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LB_0LD0LF_1RE1LG_0RB0RE_0LD---_1LD0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_306_14 : ~halts (TM_from_str "1RB0LC_1LC---_1LF0LD_0RE1LC_0LF0RE_1RG1LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_306_15 : ~halts (TM_from_str "1RB0LC_1LC1LA_1LF0LD_0RD0RE_1LB1RE_0LG---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_306_16 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RG_1LF0LE_1LD0LD_1RC0LD_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_306_17 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1LG0LE_1LF1LD_1LA---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_306_18 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD---_0LE0LD_1LG1LA_0RA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_306_19 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD---_1LE0LD_0LG1LA_0RF0RA_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_306_20 : ~halts (TM_from_str "1RB0LD_1LC0LB_1LE1RA_1RC0RD_1LG1LF_0LB---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_306_21 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA1LB_1LE---_1RF0LD_1RG1LF_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_306_22 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LA0LD_1LA1LF_0RB1RA_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_306_23 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF0RA_1LA0LF_0RB0RG_1LD0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_306_24 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD0LC_0RD0RE_0LF0RG_1LF1LB_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D G [1;1] [0;0] [1] [0] 5000%N. Qed.
