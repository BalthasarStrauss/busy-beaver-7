(* BEC7_1097.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1097) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1097_00 : ~halts (TM_from_str "1RB---_0LC0RA_0RG1RD_1LE0RB_1LF1RE_1LC0LF_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_0LG1LD_1RE0LB_1RF1LE_1RC0RF_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1097_01 : ~halts (TM_from_str "1RB---_0LC0RG_0RD1RC_1LE1RD_0LF0LE_1RA0RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0LD1LC_1RE1LD_0RF0RE_1LA0LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1097_02 : ~halts (TM_from_str "1RB---_0LC0RG_1LD0RD_1LE0LG_1RF0LE_0RC1RF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD0LD_1RE0RG_1LF0RE_0LC1LF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1097_03 : ~halts (TM_from_str "1RB---_0LC1RA_0LC1RD_0LE0RF_1RA1LD_0RG1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_0RC1LD_0RE0LF_1LA1RD_0LG1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1097_04 : ~halts (TM_from_str "1RB---_0LC1RB_1RD0RC_1LE0LF_1RG1LF_0LD0RA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1097_05 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RA_0LE0LF_1RA1LD_0LG1LF_0RD1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_1097_06 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_0LE1LG_1RB1LF_1LE1LG_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1097_07 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_1LE0LF_0LA1LF_0LG1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1097_08 : ~halts (TM_from_str "1RB---_0RC1LB_0LD0RG_0RE1LD_1RF0LC_1RC0RE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_0RD0LG_0LE1RD_1LF0RC_1LC0LE_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1097_09 : ~halts (TM_from_str "1RB---_0RC1LE_0LD0RG_1LD1LA_1RF0LE_0RF1RG_1LC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1097_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RE_0LE1LA_0RC0LF_1RC0LG_1LF1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1097_11 : ~halts (TM_from_str "1RB---_1LC0LC_1LF1RD_0RE1RD_1LC0RG_1RD0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RF1LD_0LE1LD_1RC0LG_1LD0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1097_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1RB_0RF1RG_1LD1RF_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1LB_0LF1LG_1RD1LF_1LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1097_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_0RE1LA_0RG1RF_0RE1LD_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_0LE1RA_0LG1LF_0LE1RD_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1097_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1RC0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1097_15 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0RC_1LE0LF_1RG1LF_0LD0RA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1097_16 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LD_0RB1RF_0RA0RD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RD_0LB1LF_0LA0LD_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1097_17 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF0RG_1LD1RF_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF0LG_1RD1LF_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1097_18 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_---0RF_1RA0RG_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_0RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1097_19 : ~halts (TM_from_str "1RB---_1LC1RD_1RF1LD_0LE0LG_1LB0LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1097_20 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_1LB1LA_1RB0RF_0RC0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LD0RC_1RB1RA_1LB0LF_0LC0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1097_21 : ~halts (TM_from_str "1RB---_1LC1RF_0RC0LD_1LE1LA_1RB1LB_0RB1LG_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1097_22 : ~halts (TM_from_str "1RB---_1LC1RG_0LC1LD_1RD1RE_0RA1LF_1LC0RF_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RC1RD_1LD1LE_0LA1RF_1RC0LF_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1097_23 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1RC_1LE0RC_1RB0LF_0LB1LD_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LD1LC_1RE0LC_1LB0RF_0RB1RD_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1097_24 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RB_1LE0RD_0LE0LF_1LG1LB_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_0LD0LB_1RE0LD_0RE0RF_1RG1RB_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
