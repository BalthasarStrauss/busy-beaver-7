(* BEC7_2094.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2094) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2094_00 : ~halts (TM_from_str "1RB1RB_0RC1RA_1LD1RD_1LE1RF_1RB0LE_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LA_1RD1LD_1RE1LF_1LB0RE_1LB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2094_01 : ~halts (TM_from_str "1RB1RB_1LC0LD_0LE1LD_1LB0RG_1RF0LE_0RF0RA_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2094_02 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LD1LC_1RA0LE_0LF0RE_1LG---_1RA0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2094_03 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0RA_1LE1RD_0RF0LE_0LG1RG_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD0LA_1RE1LD_0LF0RE_0RG1LG_0LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2094_04 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD---_1LE1RD_0LF0LE_1RA0RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_0LD---_1RE1LD_0RF0RE_1LA0LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2094_05 : ~halts (TM_from_str "1RB1RC_0LC0RA_---1RD_1LE1RD_1RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_---1LD_1RE1LD_1LA1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_2094_06 : ~halts (TM_from_str "1RB1RC_0LC1RF_---1LD_1LE0LG_1RB1LB_0RF0RA_1RB0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2094_07 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LD0LC_0RA0LD_1LF0RG_1LC1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LE_1RD0RC_0LA0RD_1RF0LG_1RC1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2094_08 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2094_09 : ~halts (TM_from_str "1RB1RC_1LA---_0RG1LD_1RA1RE_1LF0RE_0LF1LD_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_0LG1RD_1LA1LE_1RF0LE_0RF1RD_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2094_10 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RF0RD_1LE1RD_0LC0LE_1RB---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_1LF0LD_1RE1LD_0RC0RE_1LB---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2094_11 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RE1RF_1LD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LE1LF_1RD1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2094_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LE0RD_0RC---_0RA1LA_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LF_1RE0LD_0LC---_0LA1RA_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=110 *)
Lemma bec7_2094_13 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RD0LB_1RF0RE_0RA1LE_1RG---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_1LD0RB_1LF0LE_0LA1RE_1LG---_0RE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D E E [1] [1] [1;1;0] [1;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_2094_14 : ~halts (TM_from_str "1RB1RC_1LC1RB_0RD0LC_1RE0RF_1LE0LA_1LA1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LB_0LD0RC_1LE0LF_1RE0RA_1RA1LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_2094_15 : ~halts (TM_from_str "1RB1RC_1RC---_1RD1LC_1RE0RA_1LF0LA_0LG0LF_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1LD1RC_1LE0LA_1RF0RA_0RG0RF_1LG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2094_16 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LA---_1LE1RD_1RA0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LD_1RA---_1RE1LD_1LA0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_2094_17 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0RA_0RE1RC_0LF0RB_1RE1LG_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LD0LA_0LE1LC_0RF0LB_1LE1RG_1LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G G [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2094_18 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0RD_1LE0RA_1LF1RE_0RG0LF_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD0LD_1RE0LA_1RF1LE_0LG0RF_1RE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2094_19 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0RA_1LE1RD_1RB0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1RD0LA_1RE1LD_1LB0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2094_20 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1RB0LF_---1RG_0LG1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2094_21 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LC1LA_1LC0RD_---1RF_1LC1RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RE_0RC1RA_1RC0LD_---1LF_1RC1LG_0LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_2094_22 : ~halts (TM_from_str "1RB1RD_1RC1LE_1RD0RC_0LB1RE_1LG1LF_0LA1LE_0LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_2094_23 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD0RB_1LE0RD_0LE1LF_1LA1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD0LB_1RE0LD_0RE1RF_1RA1RA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2094_24 : ~halts (TM_from_str "1RB1RE_0LC---_0RD0LB_1LE0RA_1LF1RC_1LC0RG_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0LD0RB_1RE0LA_1RF1LC_1RC0LG_1LF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
