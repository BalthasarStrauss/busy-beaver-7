(* BEC7_1833.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1833) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1833_00 : ~halts (TM_from_str "1RB0RE_1RC0RC_0LD0RB_0RF1LE_1LG1LF_0LA1LE_0LC---") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1833_01 : ~halts (TM_from_str "1RB0RE_1RC0RE_1RD0RG_0RE---_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_1LD0LG_0LE---_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1833_02 : ~halts (TM_from_str "1RB0RF_0LC1LB_0LG1LD_1LE1LD_1RA0LD_0RA1RE_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1833_03 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1LE_1LB1RD_0RE1RA_1RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1RE_1RB1LD_0LE1LA_1LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1833_04 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LC0LD_1LA1LE_0LF0RE_0LD1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1833_05 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_0RE1LG_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_0LE1RG_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1833_06 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD---_0LE0LD_1RA1LE_0RG1RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1LD---_0RE0RD_1LA1RE_0LG1LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1833_07 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD1RC_1LE0RD_1RB0LE_1RG0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD1LC_1RE0LD_1LB0RE_1LG0LD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1833_08 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LF1LD_0LE---_1LC0LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1833_09 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1LD_1RA0RG_0LE---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1RD_1LA0LG_0RE---_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1833_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LC0LD_1RA1LD_0RB---_1RG1RF_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RC0RD_1LA1RD_0LB---_1LG1LF_0LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1833_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RA0LD_1RE0LC_1LD1RG_0RE---_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LA0RD_1LE0RC_1RD1LG_0LE---_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1833_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_1LE0LD_1LB0RD_1RG0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_1RE0RD_1RB0LD_1LG0LC_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1833_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RF0LD_1RE0LC_1RB1RF_0RG---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LF0RD_1LE0RC_1LB1LF_0LG---_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1833_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LB_0RA1LE_---1RG_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RB_0LA1RE_---1LG_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1833_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0LF_0RB1LD_0RF0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0RF_0LB1RD_0LF0RG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1833_16 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_1LD0RA_1RG---_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_1RD0LA_1LG---_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1833_17 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_1LB0RA_1RG1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_1RB0LA_1LG1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1833_18 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LE1RE_1LC0RA_1RG1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RE1LE_1RC0LA_1LG1LA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1833_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA1RG_1RA---_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA1LG_1LA---_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1833_20 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE1RF_1LB0LA_1RG0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE1LF_1RB0RA_1LG0RE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1833_21 : ~halts (TM_from_str "1RB0RF_1RC1LE_1RD0RE_1RE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RE_1LD0LE_1LE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1833_22 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LC0LD_1RA1RE_1LC0RG_0RE1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RC0RD_1LA1LE_1RC0LG_0LE1LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1833_23 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0LA_0RB1LE_1RB0LE_1RG0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD0RA_0LB1RE_1LB0RE_1LG0LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1833_24 : ~halts (TM_from_str "1RB0RG_0LC0LB_1RD1LC_1RA0RE_0RF1RE_1LB1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RB_1LD1RC_1LA0LE_0LF1LE_1RB1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
