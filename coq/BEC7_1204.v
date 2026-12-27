(* BEC7_1204.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1204) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1204_00 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0RC_0LD0LE_1RE1RF_0LA---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD0LC_0RD0RE_1LE1LF_0RA---_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1204_01 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD0RF_1LF0LA_1LB0LE_0RD0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1204_02 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0LF_1RE1RA_1LC0RB_0LG1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD0RF_1LE1LA_1RC0LB_0RG1RE_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1204_03 : ~halts (TM_from_str "1RB1LA_1RC1RG_0LC1RD_0RE1RC_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0RC1LD_0LE1LC_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1204_04 : ~halts (TM_from_str "1RB1LB_0LC0RA_1LF1LD_1LE---_0RE0RA_0LG1RA_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1204_05 : ~halts (TM_from_str "1RB1LB_1LA0LC_0LB1RD_0RE---_0RF0RC_0RG1RF_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RA0RC_0RB1LD_0LE---_0LF0LC_0LG1LF_1RC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F B C [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1204_06 : ~halts (TM_from_str "1RB1LB_1LC---_0LF0LD_0RE1RG_0RA0RD_1RD1LC_1LA1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1204_07 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RE1LA_0RG1RE_1RB0LF_1LE1LF_---0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1204_08 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD---_0LE1LD_1RF0LF_1RG0LA_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1204_09 : ~halts (TM_from_str "1RB1LC_0LA0LF_0LD0LE_0LE---_1RA1LD_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1204_10 : ~halts (TM_from_str "1RB1LC_0LC0RG_1LA1LD_1RE0LD_0RE0RF_0RB---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1204_11 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0LA_0RE1RE_1RF0RF_1LG1RE_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1LD0RA_0LE1LE_1LF0LF_1RG1LE_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1204_12 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RB_0LE0LA_0LD1RA_1RC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LB_0RE0RA_0RD1LA_1LC1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1204_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LC_0RF1RE_1LF0RG_1RB1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RC_0LF1LE_1RF0LG_1LB1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1204_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_0RF1RE_---0RD_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_0LF1LE_---0LD_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1204_15 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LD0LC_1RE0RA_1RF---_0RG1LG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_0RD0RC_1LE0LA_1LF---_0LG1RG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1204_16 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LG_1LE0RF_0RF1LE_0RD0LA_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1204_17 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD1RE_1LA0RG_1LF0RE_0LF0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LD_0LD1LE_1RA0LG_1RF0LE_0RF0RA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1204_18 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RF_1LG0RE_0RC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=001 *)
Lemma bec7_1204_19 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LD0LC_0RE0LE_---0LF_1RF0RB_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LG_1RD0RC_0LE0RE_---0RF_1LF0LB_1LA1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1204_20 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RA1LB_---0LE_1LF0LD_1LA1LF_1RB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1204_21 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RC_1LB0LE_1LF0LG_1RC1LF_0RF1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1204_22 : ~halts (TM_from_str "1RB1LD_1RC---_0LD0RD_0RG0RE_1LF1RE_0LA0LF_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0RD0LD_0LG0LE_1RF1LE_0RA0RF_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1204_23 : ~halts (TM_from_str "1RB1LD_1RC---_0LD1RC_0LA1LE_0LD0LF_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1204_24 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_1LF1LE_0LB---_1LB0LG_0LG1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
