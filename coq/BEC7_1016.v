(* BEC7_1016.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1016) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=100 *)
Lemma bec7_1016_00 : ~halts (TM_from_str "1RB1RE_0RC---_0LC1LD_1LE0LD_1RF1LG_1RA0RF_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_0RC1RD_1RE0RD_1LF1RG_1LA0LF_0LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1016_01 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0LB_0RE---_1LF0RA_1LG1RF_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD0RB_0LE---_1RF0LA_1RG1LF_1RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1016_02 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1RC_0LE0LD_0RA0LF_1RG1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD1LC_0RE0RD_0LA0RF_1LG1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1016_03 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0LC_0RA1LF_1RG1RD_1RB1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD0RC_0LA1RF_1LG1LD_1LB1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1016_04 : ~halts (TM_from_str "1RB1RE_1LC0RF_---1LD_0LE0LD_0RA1RA_0RA1RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_---1RD_0RE0RD_0LA1LA_0LA1LG_1RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1016_05 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0LG_0LF---_1RD1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0RG_0RF---_1LD1LG_0LF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1016_06 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RC_1LA1LF_0LD0LF_1LE1RG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1016_07 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RD_1LA1RG_1LF0RE_0LF0LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LD_1RA1LG_1RF0LE_0RF0RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1016_08 : ~halts (TM_from_str "1RB1RE_1RC1RE_1RD0RG_1LB---_1LF0RE_0LF0LA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_1LD0LG_1RB---_1RF0LE_0RF0RA_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1016_09 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1RC_1LE0LD_0RA1LF_1LD0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1LC_1RE0RD_0LA1RF_1RD0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1016_10 : ~halts (TM_from_str "1RB1RF_0LB1LC_1RD0RG_1LA1RE_1RD0RC_1LB0RF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB1RC_1LD0LG_1RA1LE_1LD0LC_1RB0LF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1016_11 : ~halts (TM_from_str "1RB1RF_0LC0RB_0LD1LB_1LE1LG_1RF1LE_0RA0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1016_12 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_1LD0RF_1RG0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_1RD0LF_1LG0LA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1016_13 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0RE0RG_1RC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0LE0LG_1LC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1016_14 : ~halts (TM_from_str "1RB1RF_1LC---_1LD1LC_1RE0LG_0RE1LF_1RA0LD_0LD0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1016_15 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_0LC0LE_1LB1RA_1RC---_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_0RC0RE_1RB1LA_1LC---_1LB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_1016_16 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RD0LC_0LB0RE_1LF---_1LG0RC_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0LD0RC_0RB0LE_1RF---_1RG0LC_0LB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1016_17 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LD0LC_1LE0LD_0RF0RG_0RA1RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RD0RC_1RE0RD_0LF0LG_0LA1LE_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1016_18 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_0RE0RF_1RA1RD_0LG0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_0LE0LF_1LA1LD_0RG0RB_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1016_19 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LC0LD_1LA1LD_0RA0RG_1LC0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_0RC0RD_1RA1RD_0LA0LG_1RC0LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1016_20 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RF0LD_1RE0LC_1RB0RF_0RG---_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_0LF0RD_1LE0RC_1LB0LF_0LG---_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1016_21 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RC_1LE0LD_0RA0LF_0RG---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LC_1RE0RD_0LA0RF_0LG---_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1016_22 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RC_0LD0LE_1RA1RC_---1RG_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD0LC_0RD0RE_1LA1LC_---1LG_1RE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1016_23 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD---_0LD0LE_1RA1RF_1LD0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_0RD---_0RD0RE_1LA1LF_1RD0LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1016_24 : ~halts (TM_from_str "1RB1RF_1RC1LB_1LD0RD_1RE1RD_1LA---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RB_1RD0LD_1LE1LD_1RA---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
