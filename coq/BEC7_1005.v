(* BEC7_1005.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1005) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1005_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RE0LC_1RF0RE_1RA1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LE0RC_1LF0LE_1LA1LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1005_01 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LA0RD_0RC0RB_1LF0RE_0LF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LC_1RA0LD_0LC0LB_1RF0LE_0RF0RG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1005_02 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RA0LD_1LC0LF_1RA0RG_1LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LC_1LA0RD_1RC0RF_1LA0LG_1RD0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1005_03 : ~halts (TM_from_str "1RB0RE_1RC---_0LC1LD_1RD1RA_1LF1RE_0RG0LC_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0RC1RD_1LD1LA_1RF1LE_0LG0RC_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1005_04 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0RF_1RA1LD_0RF1RE_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0RD0LF_1LA1RD_0LF1LE_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1005_05 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LC_1RA1LE_1RF1LD_1LC1RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0RC_1LA1RE_1LF1RD_1RC1LG_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1005_06 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0RG_0LA0RD_0LF---_0LB1LF_1LE1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1005_07 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD0RD_1LA1RD_1LG1RF_1RE---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_0RD0LD_1RA1LD_1RG1LF_1LE---_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1005_08 : ~halts (TM_from_str "1RB0RF_0LC---_1LE1LD_1LE1LG_1RA0LC_0RA1RE_1LC1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1005_09 : ~halts (TM_from_str "1RB0RF_0LC0LB_1RE0RD_1LB1RD_1RA1RG_1LC1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RB_1LE0LD_1RB1LD_1LA1LG_1RC1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1005_10 : ~halts (TM_from_str "1RB0RF_0LC0LE_1LF1LD_1RB---_0LB1LB_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1005_11 : ~halts (TM_from_str "1RB0RF_0RC1LE_0RD1RE_1LE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_0LD1LE_1RE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1005_12 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD1RF_1LE0LG_0LF0LE_0RA1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD1LF_1RE0RG_0RF0RE_0LA1RC_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1005_13 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1LD1RE_---1LC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1RD1LE_---1RC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1005_14 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RD1LB_1RE1RD_1LC0RA_1RG---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0LD1RB_1LE1LD_1RC0LA_1LG---_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1005_15 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0LC0LG_0RF0LB_1RA0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_0RC0RG_0LF0RB_1LA0LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1005_16 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_0RA0LE_1RG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_0LA0RE_1LG---_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1005_17 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_0RA0RF_1RG---_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_0LA0LF_1LG---_1RB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1005_18 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LE1RE_1LC0RA_0RG1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RE1LE_1RC0LA_0LG1LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1005_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RD0LC_0LE1LF_0RA1LC_1RA0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1LD0RC_0RE1RF_0LA1RC_1LA0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1005_20 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LA0LC_0RE0RG_0LA1RE_1LC1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_1RA0RC_0LE0LG_0RA1LE_1RC1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1005_21 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0LC0RA_0RG1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RC0LA_0LG1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1005_22 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RD_1LA1RE_1LA1RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LD_1RA1LE_1RA1LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1005_23 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RA_0LE0LD_1RE0RC_1RG1LB_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LA_0RE0RD_1LE0LC_1LG1RB_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_1005_24 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RA_1LE1RA_1LF0LE_1RC1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LA_1RE1LA_1RF0RE_1LC1RG_0RB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.
