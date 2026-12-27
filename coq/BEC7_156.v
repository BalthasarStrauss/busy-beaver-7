(* BEC7_156.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 156) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_156_00 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1RC_0LE0LD_1RF1LA_1RE---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD1LC_0RE0RD_1LF1RA_1LE---_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_156_01 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RG_0RE1RD_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LG_0LE1LD_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_156_02 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC0LA_0RE0RF_1RA---_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC0RA_0LE0LF_1LA---_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_156_03 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LB0RE_---0RC_1RF1LB_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RB0LE_---0LC_1LF1RB_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_156_04 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LD---_1LE0RD_0RF1RA_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RD---_1RE0LD_0LF1LA_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_156_05 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD---_0LA0LD_1RF0RF_0RG1RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1LD---_0RA0RD_1LF0LF_0LG1LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_156_06 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD---_1LE0RB_0RF1LA_1LG0RE_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD---_1RE0LB_0LF1RA_1RG0LE_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_156_07 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0RD_0RE0LA_1LF1RE_0LD0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD0LD_0LE0RA_1RF1LE_0RD0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_156_08 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0LD_1LG0RE_1RD0RF_---1RE_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0RD_1RG0LE_1LD0LF_---1LE_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_156_09 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RF1RE_1LG1RC_1RE---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LF1LE_1RG1LC_1LE---_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_156_10 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_1RG1RE_1LF0LF_1RC1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_1LG1LE_1RF0RF_1LC1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_156_11 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE1RF_1RC---_1LG0LF_1RC1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_156_12 : ~halts (TM_from_str "1RB1LB_1RC1LF_1LD0RB_---1LE_1LD1LA_1RG0LF_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_156_13 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1LE_1RE0LG_1LA0RF_0RE1RD_1LD0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_156_14 : ~halts (TM_from_str "1RB1LC_0LA1RB_1LA0RD_1RE1RC_1RF---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LB_1RA0LD_1LE1LC_1LF---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_156_15 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG0RE_1RB0RE_1RB0LC_0RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_156_16 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG0RE_1RB1LG_0RB0LC_0RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_156_17 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_156_18 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0LC_1LA0RE_0RG1RF_1RG0RA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1LD0RC_1RA0LE_0LG1LF_1LG0LA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_156_19 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LD_0LE1LD_1RF1LE_0RG0RF_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_156_20 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD---_1RD1LE_0RB1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_156_21 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_0RE1RC_1RF---_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_0LE1LC_1LF---_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_156_22 : ~halts (TM_from_str "1RB1LC_1LC1RA_1RD0LC_0LA0LE_1LD0RF_1RG---_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LA_1LD0RC_0RA0RE_1RD0LF_1LG---_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_156_23 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RF_1LA0LD_1RG0RF_1RC0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD1LF_1RA0RD_1LG0LF_1LC0LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_156_24 : ~halts (TM_from_str "1RB1LD_0RC1RA_0LD---_1LE0RF_1RF0LE_0LA0RG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LA_0RD---_1RE0LF_1LF0RE_0RA0LG_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
