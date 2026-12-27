(* BEC7_1560.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1560) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1560_00 : ~halts (TM_from_str "1RB---_0LC0LB_1LE0RD_1LB1RD_0RF0RD_1RG1RE_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1RE0LD_1RB1LD_0LF0LD_1LG1LE_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1560_01 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LB_1LE1LG_1RF1LE_1RC0RF_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1560_02 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1RD_1RC0LD_0LF1LB_1LC1LD_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LE1LD_1LC0RD_0RF1RB_1RC1RD_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1560_03 : ~halts (TM_from_str "1RB---_0LC1RC_0RC1RD_1LD1LE_0LF0LG_1LA1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1560_04 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0RD_0RB1RA_1LF0LE_0RD1RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1LE0LD_0LB1LA_1RF0RE_0LD1LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1560_05 : ~halts (TM_from_str "1RB---_0LC1RG_0RD1RC_1LE0RC_0LE0LF_1RA1RD_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_0LD1LC_1RE0LC_0RE0RF_1LA1LD_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1560_06 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1LE_1LE0RD_0LB1LF_1RG0LG_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1560_07 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RB_0LE1LG_1RA1LF_0LC1LC_0RG0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1560_08 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LG_1LE0LA_0RD0LF_1RC1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_1560_09 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RC_1LE0LF_0LA0LD_0LG1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B C [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_1560_10 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RB_0LE0LD_1RA0LF_0LE1LC_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LB_0RE0RD_1LA0RF_0RE1RC_0RG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1560_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_1LE0LD_1RE1LF_1LE1LA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_1RE0RD_1LE1RF_1RE1RA_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1560_12 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RB_0LD0LE_1RA0LF_1RG1RC_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LB_0RD0RE_1LA0RF_1LG1LC_1LF1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1560_13 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RB_0LE1LE_0LF0LD_1RF1LG_0RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD1LB_0RE1RE_0RF0RD_1LF1RG_0LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1560_14 : ~halts (TM_from_str "1RB---_1LC0LB_1LD0LB_1RE---_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1560_15 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0LB_1RE1LD_1RF0RE_0LG0RE_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1560_16 : ~halts (TM_from_str "1RB---_1LC0RA_1LE0LD_0RB1LA_1RF0LC_1RD0RG_0RF1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1560_17 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_0RD1RE_0RF1LF_0RG1LA_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_0LD1LE_0LF1RF_0LG1RA_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1560_18 : ~halts (TM_from_str "1RB---_1LC0RB_0LF1LD_0LE0RG_1LC0RF_1RA1LG_0LD1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_1560_19 : ~halts (TM_from_str "1RB---_1LC0RE_0LC1LD_1LA0RF_0RG1RF_0RD0LB_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RC1RD_1RA0LF_0LG1LF_0LD0RB_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1560_20 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_1LC1LF_0RD0LE_0RG1RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_1RC1RF_0LD0RE_0LG1LA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1560_21 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0RD1LE_1RF1LC_0LG0RB_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1560_22 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_0LE0RD_1LA0LC_1RD1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1560_23 : ~halts (TM_from_str "1RB---_1LC1RA_---1LD_1RD1RE_0RA0RF_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_---1RD_1LD1LE_0LA0LF_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1560_24 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RB_1RE1RF_0RB0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LB_1LE1LF_0LB0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
