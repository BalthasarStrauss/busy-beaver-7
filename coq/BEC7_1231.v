(* BEC7_1231.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1231) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1231_00 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RB_1LE1LD_1RB0LG_0LA0RF_0LD1RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1231_01 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RG_1RF1RE_0RC---_1LA1RF_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_1LD0LG_1LF1LE_0LC---_1RA1LF_0LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1231_02 : ~halts (TM_from_str "1RB0LA_0LB1RC_0RD1RC_1LE1RE_1LA1RF_1LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1LC_0LD1LC_1RE1LE_1RA1LF_1RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_1231_03 : ~halts (TM_from_str "1RB0LA_0LC0RD_0LE1LA_0RB0RF_1LF0LG_1RD0LC_1RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1231_04 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RB1RD_1LE1RC_---1LA_0RC1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LB1LD_1RE1LC_---1RA_0LC1LG_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1231_05 : ~halts (TM_from_str "1RB0LA_0LC1RC_0RD1RC_1LE1RE_1LA1RF_1LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LC_0LD1LC_1RE1LE_1RA1LF_1RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_1231_06 : ~halts (TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA1RG_0RF---_1LC0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LA_0RD1LE_1RA1LG_0LF---_1RC0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1231_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA0RA_1RF0LE_1RG---_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA0LA_1LF0RE_1LG---_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1231_08 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LE_0RG1RF_1RB0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RE_0LG1LF_1LB0RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1231_09 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_0LF0RC_1LG1RF_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_0RF0LC_1RG1LF_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1231_10 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA1LC_0LG0RE_1RD1RF_1RE0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA1RC_0RG0LE_1LD1LF_1LE0LD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1231_11 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RA1LD_1LC0LE_1LG0LF_---1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1231_12 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LA1LD_1LE---_1LF0LE_1RG0RC_1RB0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1231_13 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LF1LD_1RE---_1LA1RE_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1231_14 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RE1LD_1LC---_0RF0RE_1LG1RF_1RF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1231_15 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD1LF_1LE0RG_0RC0LE_1RD---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LB_1RD1RF_1RE0LG_0LC0RE_1LD---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1231_16 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RE1LA_---0RB_1RF0RE_1LG1RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1LE1RA_---0LB_1LF0LE_1RG1LE_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1231_17 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RA_1RG1RE_1LF1RE_0LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LA_1LG1LE_1RF1LE_0RD0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1231_18 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD0LC_1LB0RE_1RF0RG_---1LD_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD0RC_1RB0LE_1LF0LG_---1RD_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1231_19 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LD1RB_1LE0RG_1RF---_1LA0LG_0RD1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1231_20 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1LG_1RE0RD_0LE1LB_1RD1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1231_21 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LA1LD_1LA0RF_0LC1RA_1RD1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_0RA1RD_1RA0LF_0RC1LA_1LD1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1231_22 : ~halts (TM_from_str "1RB0LC_1LA0LE_0RD1LF_1LE1RC_0LB0RF_1RD1RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_0LD1RF_1RE1LC_0RB0LF_1LD1LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1231_23 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LG_1RE1LD_0RB0RE_1LB1LA_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1231_24 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LC_1LB---_1RB0RF_0RC0RG_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RC_1RB---_1LB0LF_0LC0LG_1RE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
