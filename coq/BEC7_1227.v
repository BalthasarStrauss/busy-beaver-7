(* BEC7_1227.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1227) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1227_00 : ~halts (TM_from_str "1RB1RC_1LC0LB_1LD0RA_1RF1LE_0LB---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1227_01 : ~halts (TM_from_str "1RB1RC_1LC1RA_0RA1LD_1RA0RE_1LF1RE_0LG0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LA_0LA1RD_1LA0LE_1RF1LE_0RG0RF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1227_02 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RC_0LD0LE_1RA1RC_---1RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD0LC_0RD0RE_1LA1LC_---1LG_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1227_03 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_1RE0RG_1RF0LA_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_1LE0LG_1LF0RA_1RB0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1227_04 : ~halts (TM_from_str "1RB1RD_0LC1LG_1RA1LC_1RA0LE_0LF0RE_1LD---_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1227_05 : ~halts (TM_from_str "1RB1RD_0RC1RF_0RD0RF_1LE1RD_0LA0LE_1LA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LF_0LD0LF_1RE1LD_0RA0RE_1RA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1227_06 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RA1LB_---1RB_1RF1LE_0LG0RF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1227_07 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RD0LC_0LB1RE_0RF---_1LB0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LD0RC_0RB1LE_0LF---_1RB0LG_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1227_08 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0RA_1LE1RD_1RB1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1RD0LA_1RE1LD_1LB1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=001 *)
Lemma bec7_1227_09 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RA_1LE0RF_0LE0LA_0RG1LE_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1LD0LA_1RE0LF_0RE0RA_0LG1RE_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E [0] [0] [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1227_10 : ~halts (TM_from_str "1RB1RD_1RC1LD_1RD0RC_0LE1LF_---1LA_0LD1RG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1227_11 : ~halts (TM_from_str "1RB1RE_0LC0RB_0RD1LD_0LE1LD_1RA0LF_---1LG_1LE0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1227_12 : ~halts (TM_from_str "1RB1RE_0LC1RC_0RE1LD_0LC0LD_1RF0RC_1RG1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LC_0LE1RD_0RC0RD_1LF0LC_1LG1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F D D (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1227_13 : ~halts (TM_from_str "1RB1RE_0LC1RG_1LD1LC_1RA---_1LB1LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1227_14 : ~halts (TM_from_str "1RB1RE_0RC0LB_1RD---_0RE---_1LF0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RB_1LD---_0LE---_1RF0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1227_15 : ~halts (TM_from_str "1RB1RE_1LC---_1LF0RD_1RC1RE_1RC1RF_1RA0LG_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RF0LD_1LC1LE_1LC1LF_1LA0RG_0RF1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1227_16 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD1RC_1LE0LD_0RA1LF_0RC0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD1LC_1RE0RD_0LA1RF_0LC0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1227_17 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC0LD_1RA1LD_0RA0RF_0LG1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC0RD_1LA1RD_0LA0LF_0RG1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=0011 *)
Lemma bec7_1227_18 : ~halts (TM_from_str "1RB1RE_1LC0RE_---1LD_1RB0LD_1RG1RF_1RG0RB_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_---1RD_1LB0RD_1LG1LF_1LG0LB_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [0] [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1227_19 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RD0LC_0LB1RE_1LA0RF_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0LD0RC_0RB1LE_1RA0LF_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1227_20 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0LE_0RF1LD_1RD1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0RE_0LF1RD_1LD1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1227_21 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RB_0RF0RB_0LG1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LB_0LF0LB_0RG1LF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1227_22 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RE1LD_0RE0LD_0LB1RA_1RG0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LE1RD_0LE0RD_0RB1LA_1LG0LB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1227_23 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RE_0LC1RC_1LF0RA_1LG1RF_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LE_0RC1LC_1RF0LA_1RG1LF_0LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1227_24 : ~halts (TM_from_str "1RB1RE_1RC---_1RD1LC_0RE0RD_1LF1RE_1LA0LG_0LC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
