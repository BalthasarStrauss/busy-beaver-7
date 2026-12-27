(* BEC7_1468.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1468) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_1468_00 : ~halts (TM_from_str "1RB---_0LC0LF_0LF1LD_0LE1LB_1RF1LG_0RG0RF_0LA0RE") c0.
Proof. solve_becpos7_vm 1000%N 4%nat D G (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1468_01 : ~halts (TM_from_str "1RB---_0LC0LF_1LD1LB_1RE1LD_1RB0RE_0LC0RG_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1468_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1RE0LG_1RB1LF_1LE0LF_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1468_03 : ~halts (TM_from_str "1RB---_0LC1LD_1LA1RD_0LB0LE_1RF1LE_0RG0RF_1RD0LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1468_04 : ~halts (TM_from_str "1RB---_0LC1RG_0LD0LC_1RE0RG_0RF0RA_1LD1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_0RD0RC_1LE0LG_0LF0LA_1RD1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1468_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RC_1LE0LD_1RF0LE_0RG1RA_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LC_1RE0RD_1LF0RE_0LG1LA_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1468_06 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RG_1RE1LG_1LF1RC_1LG0LF_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LG_1LE1RG_1RF1LC_1RG0RF_0RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1468_07 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RB_0LB0LE_0LF1LA_1RG0LF_0RG1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1468_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_0RF0LE_0LA1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_0LF0RE_0RA1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1468_09 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0RD_1LE1RA_1RB0LE_0LG0RG_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_0RD0LD_1RE1LA_1LB0RE_0RG0LG_0LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1468_10 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0LD_0RC1LG_1RF1LE_0LD0RF_0RB1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1468_11 : ~halts (TM_from_str "1RB---_1LC0RA_0RB1RD_1RE1LD_1LF1RE_1LG0LF_0RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LB1LD_1LE1RD_1RF1LE_1RG0RF_0LG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1468_12 : ~halts (TM_from_str "1RB---_1LC0RG_0LC1LD_1RC1LE_1RF1LB_0RA1RF_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC1RD_1LC1RE_1LF1RB_0LA1LF_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1468_13 : ~halts (TM_from_str "1RB---_1LC1LC_1LD1RC_0LE0LD_1RF0RC_0RG0RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_1RD1LC_0RE0RD_1LF0LC_0LG0LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1468_14 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1LD_1LA0LG_1RF0LE_0RF0RB_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1468_15 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0LD_0RD0RB_1LA0LG_1RD0LF_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1468_16 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RB_0RF1RG_1LD1RF_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LB_0LF1LG_1RD1LF_1RF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1468_17 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1LD_1RG1RF_0RG1LC_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1RD_1LG1LF_0LG1RC_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1468_18 : ~halts (TM_from_str "1RB---_1LC1RB_1RB1LD_1LA0LE_0LF1LE_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1468_19 : ~halts (TM_from_str "1RB---_1LC1RC_0RA1RD_1RF0RE_1RD0LF_0LG0RC_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_0LA1LD_1LF0LE_1LD0RF_0RG0LC_0LE1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1468_20 : ~halts (TM_from_str "1RB---_1LC1RD_0LF1RD_0RB0RE_0RB0RA_1LG0LC_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RF1LD_0LB0LE_0LB0LA_1RG0RC_0LE1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1468_21 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_1LB1LA_1RB0RF_0RC0RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LD0RC_1RB1RA_1LB0LF_0LC0LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1468_22 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_0RA0RF_1LC0RG_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_0LA0LF_1RC0LG_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1468_23 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RE_1LB1LD_1LB0RE_1LA1LG_1LD0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_1468_24 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_1LD1RE_1LF0LF_1LB0LE_0RC0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.
