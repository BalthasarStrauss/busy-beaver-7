(* BEC7_1765.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1765) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1765_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0RE_1LE0RD_0LE0LA_---0RG_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD0LE_1RE0LD_0RE0RA_---0LG_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1765_01 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD1RC_0RE---_1LF0RE_0LF0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD1LC_0LE---_1RF0LE_0RF0RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1765_02 : ~halts (TM_from_str "1RB1LB_0LC0LB_1LE1RD_0LA1RG_1RF---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1765_03 : ~halts (TM_from_str "1RB1LB_0LC0RD_0LF1LA_1RE0RB_1RB1LF_1LE0RG_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F D B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1765_04 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD---_1RE0RF_1LA0RG_0LB0LB_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD---_1LE0LF_1RA0LG_0RB0RB_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1765_05 : ~halts (TM_from_str "1RB1LB_1LC0LC_1LD1LC_0LE---_1RF0LE_0RF0RG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=01 *)
Lemma bec7_1765_06 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_0LE1RF_0RF---_1LG0LF_1RC1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1765_07 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE1RF_0RA---_1LG0LF_0RA1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1765_08 : ~halts (TM_from_str "1RB1LB_1RC0RF_0RD0RC_0LE0RE_0LF---_0RA0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1765_09 : ~halts (TM_from_str "1RB1LB_1RC1LB_1RD0RG_1RE---_1LF0RE_0LF0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RB_1LD0LG_1LE---_1RF0LE_0RF0RA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1765_10 : ~halts (TM_from_str "1RB1LB_1RC1RF_0LC1RD_0RE---_1LA1RE_1LG0RF_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LF_0RC1LD_0LE---_1RA1LE_1RG0LF_0RG1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1765_11 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD0LE_1RA0RD_0LF0LA_0RD1LG_---0LA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C D (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1765_12 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LC_1LG1RE_1RF0RE_0LB0LD_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0;1] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1765_13 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD---_1LA0LC_1RF1LE_0RG0RF_0LA0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1765_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1RF_0LE0RB_1LC0LF_---1LG_1LE1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat C D B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1765_15 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LD_0LE1LD_1RF1LE_0RG0RF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1765_16 : ~halts (TM_from_str "1RB1LC_1LB1RC_1RD1LC_---0RE_0RF1RE_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_1LD1RC_---0LE_0LF1LE_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1765_17 : ~halts (TM_from_str "1RB1LC_1RC1LB_1LD1LF_0LB1LE_---1RA_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1765_18 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RG_1LE1RD_0RF0LE_0LD1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA0LG_1RE1LD_0LF0RE_0RD1LB_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1765_19 : ~halts (TM_from_str "1RB1LD_0LC0RB_0RD1LD_0LE1LD_1RA0LF_---1LG_1RF1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1765_20 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RE1RD_1LA0RC_1LF---_1LG0RF_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LB_1LE1LD_1RA0LC_1RF---_1RG0LF_0RG1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1765_21 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_---0RF_1RG0LD_0LF0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_1765_22 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_0LG0RF_0LD---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1765_23 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LA1RC_---1RE_1LF0RE_0LF0LG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RD_1RA1LC_---1LE_1RF0LE_0RF0RG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=10 *)
Lemma bec7_1765_24 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RB_1LA0RF_1RG1RC_0LB0LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LB_1RA0LF_1LG1LC_0RB0RD_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat D A (@nil Sym) (@nil Sym) [1;1] [1;0] [1;0] [1] 5000%N. Qed.
