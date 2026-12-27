(* BEC7_1579.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1579) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1579_00 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LF0RD_---0LE_1LA1RE_1RE0RG_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_0RF0LD_---0RE_1RA1LE_1LE0LG_1LF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1579_01 : ~halts (TM_from_str "1RB0LA_1LC0RB_1LD1LA_1RE1RG_0LC0RF_---1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_1RD1RA_1LE1LG_0RC0LF_---1LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1579_02 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RG_1RF1RD_0LC0RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LG_1LF1LD_0RC0LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1579_03 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD---_1LA1LE_1LD0LF_0RF1LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RG_1RD---_1RA1RE_1RD0RF_0LF1RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1579_04 : ~halts (TM_from_str "1RB0LB_0RC---_0RD0RA_1RE0LF_1LF1RD_0RA0LG_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC---_0LD0LA_1LE0RF_1RF1LD_0LA0RG_1RE0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1579_05 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LD1LA_1RE0LD_0RE0RF_---1RG_1LC1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1579_06 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LD0RD_0RD1RE_1LA1LF_1RD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1579_07 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD0RC_0LE0RD_1LA1LF_0LA1LG_---1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1579_08 : ~halts (TM_from_str "1RB0LC_0LB1LA_1RD1RF_1RE---_0RF1RC_1LB0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB1RA_1LD1LF_1LE---_0LF1LC_1RB0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1579_09 : ~halts (TM_from_str "1RB0LC_0LC1RG_---1LD_1LE0LA_1LF1LD_0RB0RD_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1579_10 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1LE_1RE1RD_1LF0RG_0LF1LC_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1LD1RE_1LE1LD_1RF0LG_0RF1RC_0LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1579_11 : ~halts (TM_from_str "1RB0LC_1LB1LA_1RD0LG_1RE1LD_0LF0RE_1RD1LA_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1579_12 : ~halts (TM_from_str "1RB0LC_1LC0LE_0LG1RD_0RB1RE_0RF0RE_1RD---_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RE_0RG1LD_0LB1LE_0LF0LE_1LD---_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1579_13 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RG0LD_1LE1RC_0RF1RA_---1LB_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LG0RD_1RE1LC_0LF1LA_---1RB_0LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1579_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_1LA1LF_0RB1RA_0LG---_1LB1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1579_15 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RD0LC_1LE---_1LA0RF_1RB0RG_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0LD0RC_1RE---_1RA0LF_1LB0LG_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1579_16 : ~halts (TM_from_str "1RB0LC_1RC1LA_1RD1RF_1LE0RD_0LB1LE_1LG0LD_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1579_17 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1LF0LE_0RF1LD_1RG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1579_18 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RB1LD_1LC0LA_0RE0RF_1RB0RG_1RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1579_19 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RC1LB_1LE---_1RF0LD_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1579_20 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LD1LC_1RA1LE_1LF1LF_1RC0LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1579_21 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1LD_1LA1LD_0RB1RE_0RC1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1579_22 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA0RF_0RB1RE_1LB1RE_1RE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RB_1RA0LF_0LB1LE_1RB1LE_1LE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1579_23 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_---1RE_1LE1LC_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1579_24 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RC_---0RE_1RF0LG_0LF1LE_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
