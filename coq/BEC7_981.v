(* BEC7_981.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 981) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_981_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD0LE_1LA1LD_0RF1RA_0RD---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD0RE_1RA1RD_0LF1LA_0LD---_0RE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_981_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LA1LA_0RF1RE_1RF0RG_0RC1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0RA1RA_0LF1LE_1LF0LG_0LC1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_981_02 : ~halts (TM_from_str "1RB0LA_1RC1RE_0RD1RC_1LE1RF_1LA---_1LA0RG_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LE_0LD1LC_1RE1LF_1RA---_1RA0LG_0LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_981_03 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD0RE_1RG1LA_1LE0RF_1RB0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD0LE_1LG1RA_1RE0LF_1LB0LD_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_981_04 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD1LE_0RG1LA_1LA0RE_1RB0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD1RE_0LG1RA_1RA0LE_1LB0LD_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_981_05 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD1LC_0RE0RD_1LF1RE_0LG1LA_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_981_06 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RF0LD_0LE1LD_0LC1LC_0RA0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LF0RD_0RE1RD_0RC1RC_0LA0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [0;0;1] [0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_981_07 : ~halts (TM_from_str "1RB0LC_0LB0LC_1RD1LC_1RE1RG_1RF0RA_1LB0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0RC_1LD1RC_1LE1LG_1LF0LA_1RB0LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_981_08 : ~halts (TM_from_str "1RB0LC_0LC0LE_0LA1LD_1LA0RG_1RD1RF_1RG---_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RE_0RA1RD_1RA0LG_1LD1LF_1LG---_1LD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_981_09 : ~halts (TM_from_str "1RB0LC_0RC1LF_1LD0LG_1RE1LA_1RF1LE_0LD0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_981_10 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LE_1LE---_1LF0RF_1LA1LF_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_981_11 : ~halts (TM_from_str "1RB0LC_1LA0LE_1LD1LG_0RB1LD_1RF1LE_1RB0RF_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_981_12 : ~halts (TM_from_str "1RB0LC_1LA1RF_0RD0LA_1RE1RG_0LB1RC_1RB1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_0LD0RA_1LE1LG_0RB1LC_1LB1RG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F C A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_981_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD0RA_1LE1RD_1LB0LE_0RB1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD0LA_1RE1LD_1RB0RE_0LB1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_981_14 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RF_1LE1RF_1RB0LE_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LF_1RE1LF_1LB0RE_0LG1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_981_15 : ~halts (TM_from_str "1RB0LD_1LC1LG_0RC1RA_0LF1LE_0LD0LB_1RC0LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_981_16 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RD0LC_1LE1RD_1LF0RB_1LC1LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LD0RC_1RE1LD_1RF0LB_1RC1RG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_981_17 : ~halts (TM_from_str "1RB0LD_1LC1RC_0LD1RA_0LG1LE_1LA0RF_1RE1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_0RD1LA_0RG1RE_1RA0LF_1LE1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_981_18 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LC1RA_0LG1LE_1LA0RF_1RE1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_1RC1LA_0RG1RE_1RA0LF_1LE1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_981_19 : ~halts (TM_from_str "1RB0LD_1RC0LC_0LA0RC_---1RE_1LF0RB_0LG1LE_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_981_20 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_1LC0LD_0RB0RF_0RC---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LG_1RC0RD_0LB0LF_0LC---_1LB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_981_21 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RC_0LE1LD_1LF---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_981_22 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_0LG1LC_0LF1RA_1RC1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_0RG1RC_0RF1LA_1LC1LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_981_23 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RG1RF_0LB---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LG1LF_0RB---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_981_24 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD---_0LA1LE_1LA0RF_1RE1RF_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD---_0RA1RE_1RA0LF_1LE1LF_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
