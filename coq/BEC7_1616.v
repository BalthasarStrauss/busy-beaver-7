(* BEC7_1616.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1616) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1616_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF0RG_1LD0RB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF0LG_1RD0LB_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1616_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RG1RF_1LG0LG_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LG1LF_1RG0RG_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1616_02 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RE1LD_1LA0LD_---0RF_0RG1RG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LE1RD_1RA0RD_---0LF_0LG1LG_0LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1616_03 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0RB_1RA0LE_0LD1LC_1RC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD0LB_1LA0RE_0RD1RC_1LC1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1616_04 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0RA---_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0LA---_1LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1616_05 : ~halts (TM_from_str "1RB1RB_1RC1LD_1LA0RE_1LB0LD_0RF0RC_1RG0LA_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D E F [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1616_06 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RA_1RE1RF_0RF0LC_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_0RD1LA_1LE1LF_0LF0RC_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_1616_07 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RC_0LD0LE_1LA1LE_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0LC_0RD0RE_1RA1RE_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D E [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1616_08 : ~halts (TM_from_str "1RB1RC_1LA---_1RF1RD_1LE0RD_0LE0LC_0RG1RB_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1LF1LD_1RE0LD_0RE0RC_0LG1LB_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1616_09 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF0RG_1LD1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF0LG_1RD1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1616_10 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1LG_---1RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1RG_---1LG_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1616_11 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RG_0RE---_1LE1RF_0LC1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LG_0LE---_1RE1LF_0RC1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1616_12 : ~halts (TM_from_str "1RB1RD_0LC---_1RA1LC_1RE0RE_1RF1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_1LA1RC_1LE0LE_1LF1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1616_13 : ~halts (TM_from_str "1RB1RD_0LC0RA_0LE1LD_1LE0RG_1LF1RE_0RB0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LA_0RE1RD_1RE0LG_1RF1LE_0LB0RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1616_14 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RF_1LE0LC_0LF1LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1616_15 : ~halts (TM_from_str "1RB1RD_1LC---_0LE0RA_0RC1RA_0RF1LE_1RG0LC_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0RE0LA_0LC1LA_0LF1RE_1LG0RC_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1616_16 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RG1LE_1LB1RF_1RE0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LG1RE_1RB1LF_1LE0LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1616_17 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RA0LB_1RE---_1RG0RF_1RG0RD_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RC_0LA0RB_1LE---_1LG0LF_1LG0LD_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1616_18 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LC0LD_0RE1LF_1RA1RG_1LD0RC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_0RC0RD_0LE1RF_1LA1LG_1RD0LC_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1616_19 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LE1LD_1LC0LB_1RF0LE_0RF0RA_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1616_20 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RF1RD_1LE0RD_0LE1LA_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LC_0LF1LD_1RE0LD_0RE1RA_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1616_21 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RD1LB_1LF0RE_0RD1RA_0LF0LA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LG_0LD1RB_1RF0LE_0LD1LA_0RF0RA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1616_22 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA1RF_1LE1RD_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA1LF_1RE1LD_0LF0RE_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1616_23 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LA1LE_---0LF_---1LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1616_24 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_0LG0LF_---1LD_0RA1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.
