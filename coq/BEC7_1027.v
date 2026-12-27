(* BEC7_1027.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1027) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1027_00 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE1RC_1LD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE1LC_1RD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1027_01 : ~halts (TM_from_str "1RB0RF_1LC---_0RD0LC_1LE1RA_1LC1RE_1RE0RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LD0RC_1RE1LA_1RC1LE_1LE0LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1027_02 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LC0LD_1RA1RE_1LC0RG_---1RG_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RC0RD_1LA1LE_1RC0LG_---1LG_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=01 *)
Lemma bec7_1027_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LB1RE_1RG0RA_0LB1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RB1LE_1LG0LA_0RB1LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1027_04 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA1LG_1RA---_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA1RG_1LA---_0LC1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1027_05 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE0LC_0RA1LA_1RA0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE0RC_0LA1RA_1LA0LG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1027_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LG1LD_1RE---_0RB0RA_1RD0LC_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0RG1RD_1LE---_0LB0LA_1LD0RC_0LF1RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1027_07 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD0RD_1RE1RD_1LB---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD0LD_1LE1LD_1RB---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1027_08 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD1RC_0RE0LD_1LF1RG_1LD1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD1LC_0LE0RD_1RF1LG_1RD1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1027_09 : ~halts (TM_from_str "1RB0RG_0LB0LC_1RD1LC_1RA0RE_1RF1RE_1LB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB0RC_1LD1RC_1LA0LE_1LF1LE_1RB0LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1027_10 : ~halts (TM_from_str "1RB0RG_0LB0LC_1RD1LC_1RA0RE_1RF1RE_1LB0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB0RC_1LD1RC_1LA0LE_1LF1LE_1RB0LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1027_11 : ~halts (TM_from_str "1RB0RG_0LC1LC_0LE1LD_1LC1LB_1RF1LE_0RA0RF_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F A [0] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1027_12 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RA_1RE0LD_0RF1RE_1LC1LB_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LA_1LE0RD_0LF1LE_1RC1RB_1RC0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1027_13 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD1LA_0RE---_1LF0RB_0LB0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RA_1LD1RA_0LE---_1RF0LB_0RB0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1027_14 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LF0LD_0RE0RB_1LB1RE_1RA---_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_1RF0RD_0LE0LB_1RB1LE_1LA---_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1027_15 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RD0LC_1LE1RD_1LC1RF_1RA0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_0LD0RC_1RE1LD_1RC1LF_1LA0LA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1027_16 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_0LC0RA_1LB1RF_1RC1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LE0RD_0RC0LA_1RB1LF_1LC1LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1000 *)
Lemma bec7_1027_17 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LA0LD_1LE0LF_1RB0LC_0RB1RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;0;0;0] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1027_18 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RC_0RE0LD_1LC1LA_0LE1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LC_0LE0RD_1RC1RA_0RE1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1027_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB0LE_0RF0RE_1LA---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB0RE_0LF0LE_1RA---_1LE0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1027_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RB0LD_0RE0LD_1LF---_1LC0RC_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1LB0RD_0LE0RD_1RF---_1RC0LC_0LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1027_21 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB0RE_1RF---_0LF1LG_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB0LE_1LF---_0RF1RG_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1027_22 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LE1RD_1LC1RF_1LE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RE1LD_1RC1LF_1RE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1027_23 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LE1RF_0LB0RD_1RA---_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RE1LF_0RB0LD_1LA---_0LE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1027_24 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1LD_---1RF_0RA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1RD_---1LF_0LA0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
