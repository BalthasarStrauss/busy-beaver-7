(* BEC7_2058.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2058) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2058_00 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1RA_1RE1RD_1LF0RD_1RC0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1LD1LA_1LE1LD_1RF0LD_1LC0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2058_01 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LC1RA_0LG1LE_1LA0RF_1RE1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1LC_1RC1LA_0RG1RE_1RA0LF_1LE1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2058_02 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RC_1RA1RE_0RF1LG_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LC_1LA1LE_0LF1RG_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2058_03 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD1RD_1LE1RF_1RB0LE_0LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD1LD_1RE1LF_1LB0RE_0RB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2058_04 : ~halts (TM_from_str "1RB0LD_1RC0LE_0LA---_1LF1LE_0LB0RF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2058_05 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RD_0RC1LE_1LA1LG_1LB1LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2058_06 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LD0RC_0RA1LE_1LG1LA_---0LB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2058_07 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RC_---1LE_1LF1LB_1LA1LF_0LF1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2058_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LA0LD_1LD1RE_1RF1LG_0RB---_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2058_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RG_1LA1LE_1LA1LC_0RB1RA_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2058_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD0RG_1LA1LE_1LA1LF_0LA---_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2058_11 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RC_---1LE_1LF0LE_1LG0LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2058_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG0RE_0LF1RA_1LC1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG0LE_0RF1LA_1RC1LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2058_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_0LA1LC_1RG1LF_1RC1RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_0RA1RC_1LG1RF_1LC1LB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2058_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RG0RF_0RC---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LG0LF_0LC---_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_2058_15 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1LE_1LE1LA_0RB1LF_0LG1RA_---0LB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D E (@nil Sym) (@nil Sym) [1;0] [1;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2058_16 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_1LE1LB_1LA0LG_0RB0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2058_17 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LB1LD_1RA---_1RF1LE_1LA0RF_0LE0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2058_18 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD0RA_1LB1RD_1RF1RG_0RG---_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD0LA_1RB1LD_1LF1LG_0LG---_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_2058_19 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0LG_1LA---_0RF0RE_1LG1RE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0RG_1RA---_0LF0LE_1RG1LE_0RC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E C G [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2058_20 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LF_1LA1RC_1LD0LE_---0RB_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RF_1RA1LC_1RD0RE_---0LB_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2058_21 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1LG0LF_1LE---_1RD1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2058_22 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA1LD_1LC0LB_1RF1LE_1RD0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2058_23 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0RA_1RE1RG_1LF1RE_1LC0LF_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD0LA_1LE1LG_1RF1LE_1RC0RF_0LD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2058_24 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RE_1RA1LD_0RC0LD_1LB1LG_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
