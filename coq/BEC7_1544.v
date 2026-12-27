(* BEC7_1544.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1544) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1544_00 : ~halts (TM_from_str "1RB---_0LB1RC_0LD1RA_0LF1LE_1LF0RG_1RB0LD_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_0RD1LA_0RF1RE_1RF0LG_1LB0RD_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D F [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1544_01 : ~halts (TM_from_str "1RB---_0LC1RB_1RF0RD_1LE1RD_1LC0LE_1RB1RG_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1LF0LD_1RE1LD_1RC0RE_1LB1LG_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1544_02 : ~halts (TM_from_str "1RB---_0LC1RD_0RC0RD_1LE1LG_0LF1RF_1LA1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1544_03 : ~halts (TM_from_str "1RB---_0LC1RE_0RC0RD_1LA1LG_0LF1LE_0LG1LD_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1544_04 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE1RG_1LF0LE_0LA0RB_1RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LF_1RE1LG_1RF0RE_0RA0LB_1LC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1544_05 : ~halts (TM_from_str "1RB---_0RC0RA_0LC1LD_1RE0LG_1LF1RD_1LC0RF_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_0RC1RD_1LE0RG_1RF1LD_1RC0LF_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1544_06 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RC_0LE0LD_1RA0RC_1LE1RG_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LC_0RE0RD_1LA0LC_1RE1LG_0RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1544_07 : ~halts (TM_from_str "1RB---_0RC1LD_0RD0RC_1LE1RD_1LA0LF_0LG1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1544_08 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RC_0LE0LD_1RF0RC_0RG0LB_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD1LC_0RE0RD_1LF0LC_0LG0RB_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1544_09 : ~halts (TM_from_str "1RB---_0RC1RC_0LD1RA_1RE1RD_1LF0RD_1RB0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_0RD1LA_1LE1LD_1RF0LD_1LB0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1544_10 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0RE_1LE1RC_0RG0LF_1LE0LF_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1LD0LE_1RE1LC_0LG0RF_1RE0RF_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1544_11 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RB_1LE1RC_0RG0LF_1LE0LF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LB_1RE1LC_0LG0RF_1RE0RF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1544_12 : ~halts (TM_from_str "1RB---_1LB1RC_0RA0RD_1RE0RC_1LF0RA_1RA0LG_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LA0LD_1LE0LC_1RF0LA_1LA0RG_0RF1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A G G (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1544_13 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LD_0LB---_1RF1LE_0RG0RF_0LA0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1544_14 : ~halts (TM_from_str "1RB---_1LC0LG_0RC0RD_1LF1LE_1RC0LE_1LB0LA_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1544_15 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0LC_1LE1RB_1LF0LA_1RG1LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1544_16 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA1LE_1LF0RD_1RC0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1544_17 : ~halts (TM_from_str "1RB---_1LC1LE_1LF1LD_0RD0RB_1RD0LE_1LA0LG_0RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1544_18 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1RA0RF_1RE0RG_1RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1LA0LF_1LE0LG_1LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1544_19 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_0RG0RF_1RF0RA_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_0LG0LF_1LF0LA_1LF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1544_20 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE1RG_1RA0RF_1RD0RF_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE1LG_1LA0LF_1LD0LF_1RE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1544_21 : ~halts (TM_from_str "1RB---_1LC1RD_1LA0LB_0LG1LE_1RF1LE_0RD0RF_0LA0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1544_22 : ~halts (TM_from_str "1RB---_1LC1RD_1RC1LB_1LE0RD_1RF0RA_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1LC1RB_1RE0LD_1LF0LA_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1544_23 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_1LD0RF_1RG0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_1RD0LF_1LG0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1544_24 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LB1LD_1LA1LF_1RD0LC_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.
