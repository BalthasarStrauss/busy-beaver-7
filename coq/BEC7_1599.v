(* BEC7_1599.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1599) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1599_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0RG_0RE1RC_1LF1RD_0LG1LF_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1LD0LG_0LE1LC_1RF1LD_0RG1RF_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1599_01 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RA_1RE1RD_1LF0RD_1RB0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1LD1LA_1LE1LD_1RF0LD_1LB0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1599_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_1LA0LF_1RB1LE_1RE0LG_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1599_03 : ~halts (TM_from_str "1RB---_0RC0LF_0LD1RC_1LE0RB_1LB0LD_1LA0LG_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1599_04 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_0LE1LF_0RA1LC_1LD1RG_0LG0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1599_05 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RA_0LE0LF_1RA1LD_0LG1LF_0RD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1599_06 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RA_0LE1LG_1RA1LF_0RD0LG_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1599_07 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LG_0LE1LD_1RA1LF_0LC0LD_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D B C [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1599_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0LE_1LE0RF_0RD0LC_1RG0LG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0RE_1RE0LF_0LD0RC_1LG0RG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1599_09 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RE_0LF0LE_0RA1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LE_0RF0RE_0LA1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1599_10 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RB_0LE1LC_0LF1LA_1RB1LG_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1599_11 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0RD_1LE0RA_1RB0LE_1RB1RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_0RD0LD_1RE0LA_1LB0RE_1LB1LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_1599_12 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG1LG_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG1RG_0LD1LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat A C (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1599_13 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE1LG_1RA0LF_0LE0LB_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_1RE1RG_1LA0RF_0RE0RB_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1599_14 : ~halts (TM_from_str "1RB---_1LC---_0LE1LD_1LC0LB_1RF0LE_0RF0RG_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1599_15 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1LD_1LC0LG_1RB0RF_1RC0RE_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1599_16 : ~halts (TM_from_str "1RB---_1LC0LE_0LF0RD_1LE1LD_0LB0RF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1599_17 : ~halts (TM_from_str "1RB---_1LC0LG_0RF1RD_1LE1RD_1LC0LE_1RB1RC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0LF1LD_1RE1LD_1RC0RE_1LB1LC_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1599_18 : ~halts (TM_from_str "1RB---_1LC0RA_0LE1RD_0RG1RE_1LF1RE_0RC0LF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RE1LD_0LG1LE_1RF1LE_0LC0RF_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1599_19 : ~halts (TM_from_str "1RB---_1LC0RA_0RE1RD_1LE1RD_1LF0LE_0RF1RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LE1LD_1RE1LD_1RF0RE_0LF1LG_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1599_20 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0RE0LD_0LC1RF_0RG---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0LE0RD_0RC1LF_0LG---_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1599_21 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_0LG0LF_1RG1LE_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1599_22 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC0RD_0RB0LF_0LE1RA_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC0LD_0LB0RF_0RE1LA_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1599_23 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LF_0RB1RF_1LC0RD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RF_0LB1LF_1RC0LD_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1599_24 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1LG_1LA1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
