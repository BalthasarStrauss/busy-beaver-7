(* BEC7_696.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 696) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_696_00 : ~halts (TM_from_str "1RB1RA_0RC1LG_0LD---_0RE0LC_1LF0RA_1LD0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RG_0RD---_0LE0RC_1RF0LA_1RD0LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C D [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_696_01 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RB_0LD1RE_1LF1LB_1LG1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LB_0RD1LE_1RF1RB_1RG1RE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_696_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF1RG_1LD0RB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF1LG_1RD0LB_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_696_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RE1LD_1RB0LD_0RB1RF_1LA0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LE1RD_1LB0RD_0LB1LF_1RA0LG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_696_04 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LC1LD_1RE1LB_1RA0RE_0RB1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0RC1RD_1LE1RB_1LA0LE_0LB1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_696_05 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LD0LD_1LE1RG_0RA0LE_0RC0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0RD0RD_1RE1LG_0LA0RE_0LC0LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_696_06 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LD1LD_1RE0LC_0RE1RA_0LG1LB_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_696_07 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RG1LD_0RE0LD_0LF0RF_0LC1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LG1RD_0LE0RD_0RF0LF_0RC1LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_696_08 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD---_1RF0LE_0LD1LD_0RF0RA_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_696_09 : ~halts (TM_from_str "1RB1RB_1LC0LD_1LE1LD_1LB0RF_1RF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_696_10 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LD1LC_1RE0LF_1RB1LA_1LG0RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_696_11 : ~halts (TM_from_str "1RB1RB_1RC0LE_0RD1RA_1LA---_0LB1LF_1LB0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RE_0LD1LA_1RA---_0RB1RF_1RB0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_696_12 : ~halts (TM_from_str "1RB1RB_1RC0LF_0LD0RC_0RA1LE_1LG1LA_---0LB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_696_13 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0RA_1LE1RD_0RF0LE_1LD1RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD0LA_1RE1LD_0LF0RE_1RD1LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_696_14 : ~halts (TM_from_str "1RB1RC_0LA1RG_0RD0LC_1LE1RF_1LC1RE_---0RG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LG_0LD0RC_1RE1LF_1RC1LE_---0LG_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_696_15 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1LE_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1RE_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_696_16 : ~halts (TM_from_str "1RB1RC_1LA0RG_---1RD_1LE0RD_0LE0LF_1RA1RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_---1LD_1RE0LD_0RE0RF_1LA1LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_696_17 : ~halts (TM_from_str "1RB1RC_1RC0RB_0LD1LE_1RA1LE_1LF1LC_0LG---_0LA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_696_18 : ~halts (TM_from_str "1RB1RC_1RC0RD_1LD1RA_---1LE_1RG0LF_0LE1LF_0RG1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_696_19 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LD0RG_1LB0LE_1LB1LF_0LB---_1RA0RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_696_20 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_1LE0RG_1RF1RE_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_1RE0LG_1LF1LE_1RB0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_696_21 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RF_0RE1RG_0LC1RE_1LB0RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LF_0LE1LG_0RC1LE_1RB0LF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_696_22 : ~halts (TM_from_str "1RB1RD_0LC---_1RA1LC_1LD0RE_1RF1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_1LA1RC_1RD0LE_1LF1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_696_23 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0LE_1LE1RD_1LA0LE_1RG---_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LF_1RD0RE_1RE1LD_1RA0RE_1LG---_0LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_696_24 : ~halts (TM_from_str "1RB1RD_0RC0RG_0LD---_0LE0LD_1RA0RF_1LD1RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LG_0RD---_0RE0RD_1LA0LF_1RD1LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
