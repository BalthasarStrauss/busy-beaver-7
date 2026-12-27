(* BEC7_1803.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1803) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1803_00 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RA_1LE1RD_0LF0LE_1RG1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LA_1RE1LD_0RF0RE_1LG1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1803_01 : ~halts (TM_from_str "1RB0LB_1RC1LA_0LC0RD_1RE1RG_1LB1RF_1LC0RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_0RC0LD_1LE1LG_1RB1LF_1RC0LF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1803_02 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0LG_1LA1LE_---1LF_0RC0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1803_03 : ~halts (TM_from_str "1RB0LB_1RC1LG_0LD0RC_1RA0LE_---1LF_1RE0LG_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1803_04 : ~halts (TM_from_str "1RB0LC_0RC0LE_0LD0RC_0RE1LF_1RC1LG_1RE---_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1803_05 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD0RC_1LE1RC_0LF---_1LA0LE_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD0LC_1RE1LC_0RF---_1RA0RE_0LG1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1803_06 : ~halts (TM_from_str "1RB0LC_1LA1RF_0RD0LC_1LE---_1LA0RF_1RB0RG_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_0LD0RC_1RE---_1RA0LF_1LB0LG_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1803_07 : ~halts (TM_from_str "1RB0LC_1LC0RC_0LD1RC_1RG1RE_1LF0RE_0LF1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_0RD1LC_1LG1LE_1RF0LE_0RF1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1803_08 : ~halts (TM_from_str "1RB0LC_1LC1LE_---0LD_1LE0RD_0LF1LE_1RG1LG_1RD1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1803_09 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RG_1LE0LE_0RF0LD_0LC1LB_0RC0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1803_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RG_1RE1LE_0LE1LA_0RB1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD0LG_1LE1RE_0RE1RA_0LB1RE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1803_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RC0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LC0LA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_1803_12 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RF_1LB0LE_0LF0LD_0RC0RA_---1LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1803_13 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1LF0LE_1LD1LD_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1803_14 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LD1LC_1RA1LE_0LG1LF_1LC0LD_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1803_15 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RE1LD_1LA1LF_0RB1RA_1LA0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1803_16 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LD1LA_1RE1LC_1RF0RE_---1RG_0RA0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1803_17 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD1RC_0RB0LD_0RF0LB_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1RD1LC_0LB0RD_0LF0RB_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1803_18 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LD1LC_1RE1LF_0RF0RE_1LD1LA_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1803_19 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD0RG_0LD0LE_1LA1LE_1RB0RF_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1803_20 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_0LE1LB_1LA0RG_0RB1RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1803_21 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RG1RD_1LA0RF_0LA1LD_1RD1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1LC_1LG1LD_1RA0LF_0RA1RD_1LD1LB_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1803_22 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_1RA1LE_1RA1LF_1RG0LG_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1803_23 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RE0LD_0LB1LA_1LG1RF_1LC0RF_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1803_24 : ~halts (TM_from_str "1RB0LE_1LC1LG_0LD0LB_1LE0RA_1RF1LE_0RA0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
