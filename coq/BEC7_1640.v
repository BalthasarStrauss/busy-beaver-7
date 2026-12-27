(* BEC7_1640.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1640) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1640_00 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD0LG_1LE1RA_---0LF_1RC1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1640_01 : ~halts (TM_from_str "1RB1RF_0RC1RA_0LD0RD_1LE0RG_1RB0LE_1LF0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LA_0RD0LD_1RE0LG_1LB0RE_1RF0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1640_02 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LC1LA_0RE1RG_1LC1RE_1LC0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_0RC1RA_0LE1LG_1RC1LE_1RC0LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1640_03 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE1RG_1LC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE1LG_1RC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1640_04 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RE_0LE---_0LG1RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LE_0RE---_0RG1LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1640_05 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RE_1LC---_0RD1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LE_1RC---_0LD1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1640_06 : ~halts (TM_from_str "1RB1RF_1LB1RC_---1RD_1RE0RE_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1LC_---1LD_1LE0LE_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1640_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0LC1LB_1RE1LB_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE0RD_0RC1RB_1LE1RB_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1640_08 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LC0LD_1RA1RE_1LC0RG_---1LE_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0RC0RD_1LA1LE_1RC0LG_---1RE_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1640_09 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1RA_1RE1RD_1LF0RD_1RC0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1LD1LA_1LE1LD_1RF0LD_1LC0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1640_10 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD1RC_1LE0LD_0RA1RC_0RA0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD1LC_1RE0RD_0LA1LC_0LA0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1640_11 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0LG_0RE0LD_1LC1RA_0RB---_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD0RG_0LE0RD_1RC1LA_0LB---_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1640_12 : ~halts (TM_from_str "1RB1RF_1RC0RE_1RD1LB_0RE---_0RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LE_1LD1RB_0LE---_0LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1640_13 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LC1LD_0RA1LE_0LD---_0RA1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_0RC1RD_0LA1RE_0RD---_0LA1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1640_14 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD---_1LE1RC_0RG0LF_0RB0LE_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1LD---_1RE1LC_0LG0RF_0LB0RE_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1640_15 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0RE_0RE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD0LE_0LE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1640_16 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1RC_1LE0LD_0RA0RG_0RB0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD1LC_1RE0RD_0LA0LG_0LB0LE_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1640_17 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1RC_1LE0LD_0RA0RG_0RA0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD1LC_1RE0RD_0LA0LG_0LA0LE_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1640_18 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RD0LC_0RE1RA_1RE1RF_1LB0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1RC_1LD0RC_0LE1LA_1LE1LF_1RB0LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1640_19 : ~halts (TM_from_str "1RB1RG_0LC0LB_0RG1RD_0RE1RD_1LF0RA_1LB1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_0LG1LD_0LE1LD_1RF0LA_1RB1LD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1640_20 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LD1LB_1LA0LB_1RF1LE_0RA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F A [0] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1640_21 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1RC_1RE1LC_0LF---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA1LC_1LE1RC_0RF---_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1640_22 : ~halts (TM_from_str "1RB1RG_1LC0LB_0LE1LD_1RC1LB_1RF0LE_0RF0RA_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1640_23 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC0LA_0RF---_1RG0RA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC0RA_0LF---_1LG0LA_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1640_24 : ~halts (TM_from_str "1RB1RG_1LC1RG_1LD1RC_0RE0LD_1LC1RF_---0RA_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LG_1RD1LC_0LE0RD_1RC1LF_---0LA_0LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.
