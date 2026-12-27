(* BEC7_806.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 806) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_806_00 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD1RB_1LA0LG_1RF1LE_0RB0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_806_01 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD---_1RE1LD_1RD1RB_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_806_02 : ~halts (TM_from_str "1RB1LC_1LA0LG_0LD0RE_1LE---_1RF1LD_0RF1RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_806_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_0RF1RE_---0RD_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_0LF1LE_---0LD_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_806_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_1RE1RC_1RF---_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_1LE1LC_1LF---_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_806_05 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LE0RD_0RC1RC_0LG1LF_1LA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_1RE0LD_0LC1LC_0RG1RF_1RA0LD_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_806_06 : ~halts (TM_from_str "1RB1LC_1RC0LE_0LD0RF_1LE0LA_1LB1LE_0RC1RG_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_806_07 : ~halts (TM_from_str "1RB1LC_1RC0LF_0LD0RG_1RA0LE_1LG1LA_1LB0LB_0RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_806_08 : ~halts (TM_from_str "1RB1LC_1RC0RB_0LD1LG_0LA1LE_1RG0LF_0LE---_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_806_09 : ~halts (TM_from_str "1RB1LC_1RC1RC_0RD1RG_1RE---_1LF1RD_0LF1LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LC_0LD1LG_1LE---_1RF1LD_0RF1RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_806_10 : ~halts (TM_from_str "1RB1LD_1LC0RA_0RE1RA_1LE1RD_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_0LE1LA_1RE1LD_0LF0RE_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_806_11 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RG_1LE0RC_0LA0LF_0LE1LD_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1LD1LG_1RE0LC_0RA0RF_0RE1RD_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_806_12 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RG_0RC1LE_1LA---_1LB0LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_806_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RB_1LE1LB_1LF0LE_0LG1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_806_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD0RA_1LA0LE_1LG1LF_1LA---_0LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_806_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1RF_0LA1LE_0LD1RC_0LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_806_16 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1RG_0LA1LE_0LD1RF_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_806_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF1LG_1LB1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_806_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1RB0LF_0RB1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_806_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RA0LE_1LF0LG_1LB0LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_806_20 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1LG0LE_1RF0LB_1RC1LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_806_21 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LD1LE_0LA1LC_1RF0LE_0RF0RB_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_806_22 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RD1LB_1RE0RD_0LA1LF_1RD1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_806_23 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_0LC0LE_1LF0LA_1RG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_806_24 : ~halts (TM_from_str "1RB1LE_0LC1RG_1LD1LC_1RA---_0LF0LE_1LA1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
