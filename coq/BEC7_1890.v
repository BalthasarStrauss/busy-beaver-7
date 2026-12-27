(* BEC7_1890.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1890) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1890_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RA1RF_1RA0RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1LA0LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1890_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RG1RF_1LA0LA_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LG1LF_1RA0RA_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1890_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_---0RF_1RG0LC_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_---0LF_1LG0RC_1RE1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1890_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1LB0RF_1RG---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1RB0LF_1LG---_0RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1890_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1RF0RE_1RG1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1LF0LE_1LG1LB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1890_05 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LC0LD_1RE1LD_1RF0RA_1LF1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_0RC0RD_1LE1RD_1LF0LA_1RF1LD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1890_06 : ~halts (TM_from_str "1RB1RA_1LC1LB_0LE1LD_0LB0LG_1RF0LE_0RF0RA_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1890_07 : ~halts (TM_from_str "1RB1RA_1LC1RE_---1LD_1LA0LD_0RF0RA_0RG1RC_1RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_---1RD_1RA0RD_0LF0LA_0LG1LC_1LG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1890_08 : ~halts (TM_from_str "1RB1RA_1LC1RG_0LE1LD_0LC1LC_1RF1LE_0RA0RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1890_09 : ~halts (TM_from_str "1RB1RA_1RC0RA_0LC1LD_1RF0LE_0LD1LE_1RG---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_0RC1RD_1LF0RE_0RD1RE_1LG---_1RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1890_10 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LE_0RA1LE_---0LC_1RG0RF_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0RE_0LA1RE_---0RC_1LG0LF_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1890_11 : ~halts (TM_from_str "1RB1RA_1RC1LE_1LD0LF_0RA0RB_1LF1RG_---0LC_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RE_1RD0RF_0LA0LB_1RF1LG_---0RC_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1890_12 : ~halts (TM_from_str "1RB1RB_0RC0RB_1RD0RA_1LE1RD_0LF0LE_1LG1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LB_1LD0LA_1RE1LD_0RF0RE_1RG1RD_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1890_13 : ~halts (TM_from_str "1RB1RB_1RC1LD_1RD1RG_1LE0LA_0LF0LE_1RF0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RD_1LD1LG_1RE0RA_0RF0RE_1LF0LC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1890_14 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0RB_1RB0LE_0LG1LC_0LA1RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0LB_1LB0RE_0RG1RC_0RA1LD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1890_15 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD0RG_1RE1RB_1LF1RE_1LC0LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LC_0LD0LG_1LE1LB_1RF1LE_1RC0RF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1890_16 : ~halts (TM_from_str "1RB1RC_0LA0RG_0LD---_1RA1RE_1LF0RE_0LF0LD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_0RD---_1LA1LE_1RF0LE_0RF0RD_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1890_17 : ~halts (TM_from_str "1RB1RC_0LC---_0RE1LD_1RA0RF_0LD1RE_1LG1RF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_0LE1RD_1LA0LF_0RD1LE_1RG1LF_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1890_18 : ~halts (TM_from_str "1RB1RC_0RC1LE_1LD0RC_0LD1LA_---1RF_0LA1RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1RE_1RD0LC_0RD1RA_---1LF_0RA1LG_0LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1890_19 : ~halts (TM_from_str "1RB1RC_0RC1RD_0RD---_1LE1RB_0LE1LF_1RA1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LD_0LD---_1RE1LB_0RE1RF_1LA1LG_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1890_20 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RG_---1RG_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LG_---1LG_1RD1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1890_21 : ~halts (TM_from_str "1RB1RC_1LB0RA_1RD1RA_1LE---_0RG1LF_0LE0LF_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB0LA_1LD1LA_1RE---_0LG1RF_0RE0RF_1LE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F E [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1890_22 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LE1LD_0LB0RG_1RF0LE_0RF1RB_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [1;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1890_23 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RG0LD_0LE1LB_1LF0LD_0RD---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LG0RD_0RE1RB_1RF0RD_0LD---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1890_24 : ~halts (TM_from_str "1RB1RC_1LC1RB_0RD0LC_1LB1RE_---0RF_1RA0RG_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_0LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
