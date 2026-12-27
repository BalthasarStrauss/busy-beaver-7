(* BEC7_1910.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1910) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1910_00 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_---1RA_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1910_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RC_0LD0LE_1RA1RC_1LG1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LC_0RD0RE_1LA1LC_1RG1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1910_02 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RB_0LA1LB_1RC0LE_1RG0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LB_0RA1RB_1LC0RE_1LG0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1910_03 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RE1LA_1RF0LD_1RC0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_1910_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD1RD_---1RE_0RB0LF_0LG1LA_1LA0RE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;0;1] [1;1;0;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1910_05 : ~halts (TM_from_str "1RB1LE_1RC1LF_0LD0RC_1RA0LA_0RC0LF_1LB0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1910_06 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1RG_1LE0LD_1LF1LD_1LA0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD1LG_1RE0RD_1RF1RD_1RA0LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1910_07 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1RD_1LE0LD_1LA0LF_1LG1LD_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1910_08 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0LE0RD_0RA---_0RF0LG_1RB0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1910_09 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0LE0RD_0RA---_0RG0LG_1RB0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_1910_10 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LD0LB_1RE---_1LA1LE_0LE0LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1910_11 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RA_0LE0RD_0LA1RE_1LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1910_12 : ~halts (TM_from_str "1RB1LF_1LC---_0LA0RD_1RG0RE_1RC1RG_1RC0LF_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_0RA0LD_1LG0LE_1LC1LG_1LC0RF_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1910_13 : ~halts (TM_from_str "1RB1LF_1LC0LG_0LD0LC_1RD0LE_0RF1RE_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RG_0RD0RC_1LD0RE_0LF1LE_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1910_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RE0LD_0LC1LB_1RF0RB_0RG0RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LE0RD_0RC1RB_1LF0LB_0LG0LD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1910_15 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RE0RD_0LF1LE_0LD1RA_1LA0RG_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_1910_16 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_---1RF_0RB0RG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_---1LF_0LB0LG_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1910_17 : ~halts (TM_from_str "1RB1LF_1LC1RC_0RE1LD_1LC0LD_---0RA_1RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LC_0LE1RD_1RC0RD_---0LA_1LG0LF_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1910_18 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0LG_0LF1LE_1LG1LC_1LA0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1910_19 : ~halts (TM_from_str "1RB1LF_1RC1RA_0LD0RD_1RA1LE_1RC0LE_0RG1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LA_0RD0LD_1LA1RE_1LC0RE_0LG1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1910_20 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD1RF_1LE0RG_0LE1RF_1LA0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD1LF_1RE0LG_0RE1LF_1RA0LC_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1910_21 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RE1LA_---1LB_1RF0LG_1LC0RF_0LE0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1910_22 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD1LB_1LA0LB_1RF0LE_0RF0RA_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1910_23 : ~halts (TM_from_str "1RB1LG_0LC1LG_1LD1LB_1LE0LB_0RF---_0RF0RA_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1910_24 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RA_1RE0RC_1LF1RD_0LD0LG_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LA_1LE0LC_1RF1LD_0RD0RG_1LC0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
