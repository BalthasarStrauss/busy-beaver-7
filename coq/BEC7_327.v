(* BEC7_327.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 327) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_327_00 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0LF_0RG1LE_1RC0LE_---1RD_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0RF_0LG1RE_1LC0RE_---1LD_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_327_01 : ~halts (TM_from_str "1RB0RE_0LB0LC_1RD1LC_1LE1RA_1RF1RE_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0RC_1LD1RC_1RE1LA_1LF1LE_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_327_02 : ~halts (TM_from_str "1RB0RE_0RC1RA_0LD1LG_1LE1RG_0RA0LF_0LC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LA_0RD1RG_1RE1LG_0LA0RF_0RC0RE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_327_03 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LG1RD_1RC1LA_---0RF_1RC1RG_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1RG1LD_1LC1RA_---0LF_1LC1LG_1LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_327_04 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD1LB_1RA0LC_0RA0RF_0LA1RD_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_327_05 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_1LC1LB_0RF1RC_1LG0RE_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_327_06 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RD0LC_0LE1RC_0RA0RF_1LG0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1LD0RC_0RE1LC_0LA0LF_1RG0LG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_327_07 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD---_0RE1LG_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD---_0LE1RG_0LG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_327_08 : ~halts (TM_from_str "1RB0RE_1RC0RE_0RD0RG_1LA---_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_0LD0LG_1RA---_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_327_09 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD---_1LA1RG_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_0LD---_1RA1LG_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_327_10 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LD0RB_1RE1RB_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_1RD0LB_1LE1LB_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_327_11 : ~halts (TM_from_str "1RB0RF_0LC1RD_1RE1LA_0RE---_1LC1RE_1LG1RF_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LD_1LE1RA_0LE---_1RC1LE_1RG1LF_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_327_12 : ~halts (TM_from_str "1RB0RF_0RC0LA_0LD---_0LE0LC_1LF1LC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_327_13 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1LE1RG_0LA0LE_1LE1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1RE1LG_0RA0RE_1RE1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_327_14 : ~halts (TM_from_str "1RB0RF_0RC1RA_0RD1RF_1LE0RD_0LE1LA_1RB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0LD1LF_1RE0LD_0RE1RA_1LB0RG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_327_15 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD0LC_1LE1RA_1RB0LE_1RG0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD0RC_1RE1LA_1LB0RE_1LG0LE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_327_16 : ~halts (TM_from_str "1RB0RF_0RC1RC_1RD1RC_1LE---_---1LA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LC_1LD1LC_1RE---_---1RA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_327_17 : ~halts (TM_from_str "1RB0RF_1LC---_0RD0LC_1LE1RA_1LC1RE_1RD0RG_1RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LD0RC_1RE1LA_1RC1LE_1LD0LG_1LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_327_18 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE1LD_1LC0LD_1RB1RE_1RG---_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LE1RD_1RC0RD_1LB1LE_1LG---_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_327_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LB1RE_0RA1RE_---0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RB1LE_0LA1LE_---0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_327_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LB1RE_0RA1RE_---1RG_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RB1LE_0LA1LE_---1LG_1RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_327_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE---_1LF1LC_0RG0RB_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE---_1RF1RC_0LG0LB_1LB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_327_22 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE1RD_1RC0RD_0RB0LE_1RG1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE1LD_1LC0LD_0LB0RE_1LG1RD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_327_23 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_1RE1LD_1LF1RA_0RE1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_1LE1RD_1RF1LA_0LE1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_327_24 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_0RA1RA_1LG---_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_0LA1LA_1RG---_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
