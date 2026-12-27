(* BEC7_1462.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1462) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1462_00 : ~halts (TM_from_str "1RB1LD_1RC1RD_0LA0RC_1LG1LE_0RF0RA_---0LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1462_01 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RE_---0LA_0RG1RF_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LE_---0RA_0LG1LF_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1462_02 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LE1LD_1LB1LB_1LA0RG_1RA0RB_---0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1462_03 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_---0LF_0RG0LG_0LD0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1462_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0LC_1RE0LC_0LG0RF_0RE1LB_1RD1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_1462_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RB_1LE---_0LA1LF_1LD0LC_0LE1RC") c0.
Proof. solve_bec7_vm 1000%N 0%nat E C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1462_06 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RB_1RA1LG_1LF1LE_1RC0LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1462_07 : ~halts (TM_from_str "1RB1LE_1LC---_1RD0LD_1RE0LG_1RF0RE_0LC1LF_0RA1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1462_08 : ~halts (TM_from_str "1RB1LE_1LC0LD_0LE1LD_0LB0RG_1RF0LE_0RF0RA_0RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1462_09 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LE0LD_1RE---_0LF1RB_1RG1LF_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1462_10 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0RC_0LA1RC_1LF0LG_1RA0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1462_11 : ~halts (TM_from_str "1RB1LE_1RC0LF_0LD0RG_---1RE_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1462_12 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1LD_0LE1RD_0LA1LF_---1LG_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1462_13 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD1LC_1LE1RD_0LE1LA_---1RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD1RC_1RE1LD_0RE1RA_---1LG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1462_14 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RD0LD_1RA1LE_0RB0LF_1LA0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1462_15 : ~halts (TM_from_str "1RB1LF_0LC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1462_16 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0LE0RD_0RA0LA_---0LG_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1462_17 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_1LA0LG_0RE0RA_0LB0LG_1LD0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1462_18 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_1LA0LG_0RE0RA_0LB1RC_1LD0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1462_19 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RC_1LE---_0LF0LD_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1462_20 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LC0LD_0RE1RE_0LF---_1LA1LG_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1462_21 : ~halts (TM_from_str "1RB1LF_0RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1462_22 : ~halts (TM_from_str "1RB1LF_1LB1LC_1RD1LC_1RE0RD_0LF0RG_0LA1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=11 *)
Lemma bec7_1462_23 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0RD_1RD0RB_0LF1LG_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA0LD_1LD0LB_0RF1RG_0LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F G [0;1] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1462_24 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RD0LC_0RD0RE_0LF0RG_1LA---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
