(* BEC7_590.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 590) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_590_00 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC0LA_1RE0RG_1RF0LB_1LC0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC0RA_1LE0LG_1LF0RB_1RC0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_590_01 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LD---_1LA0RE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RD---_1RA0LE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_590_02 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA1RC_1RE1RB_1LF1RB_0LG0LE_---0RB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C D (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [0;1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_590_03 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1RC_0LE1LD_0LF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_590_04 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0RG_1RE1RD_1LA0RA_0LB0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD0LG_1LE1LD_1RA0LA_0RB0RB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_590_05 : ~halts (TM_from_str "1RB1LB_1LA0RC_0LD0RB_1LE0LF_1RF1LC_---1LG_1LD1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_590_06 : ~halts (TM_from_str "1RB1LB_1LC0LB_1LD1RA_1LE---_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_590_07 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RC_1RE1RC_0RF---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LC_1LE1LC_0LF---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_590_08 : ~halts (TM_from_str "1RB1LB_1RC1RF_1LD0LC_0LE1LC_0RA---_1LF1RG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LF_1RD0RC_0RE1RC_0LA---_1RF1LG_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_590_09 : ~halts (TM_from_str "1RB1LB_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0RB---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0LB---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_590_10 : ~halts (TM_from_str "1RB1LC_0LC1RG_0LA0RD_1LE---_1RF0RE_0LF1LB_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_590_11 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LA_1LF1RE_---0RB_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RA_1RF1LE_---0LB_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_590_12 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LE_1RA---_1LF0LE_1LA1LF_1RB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_590_13 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LD_0LE1LD_1RF0LE_0RF1RB_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_590_14 : ~halts (TM_from_str "1RB1LC_1LC0LE_---1LD_1LA0RE_0RD1RF_1RD0LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_590_15 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LA_1RA1LE_---1LF_1LC0LG_0RA0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_590_16 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RB_0RF1RB_---1LG_0LG1LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_590_17 : ~halts (TM_from_str "1RB1LC_1LC1RA_1LA0LD_0RE0LC_1RF---_1RE0RG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LA_1RA0RD_0LE0RC_1LF---_1LE0LG_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_590_18 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LA0RD_0RE1RC_1LF0RG_0LF1LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_1RA0LD_0LE1LC_1RF0LG_0RF1RC_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_590_19 : ~halts (TM_from_str "1RB1LC_1RC0LG_0LD0RF_1LE0LA_1LB---_0RC1RB_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_590_20 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1LD_0LE0RF_1LF---_0RG0RD_1LG0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_590_21 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD1RE_1LA0RG_1LF0RE_0LF0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LD_0LD1LE_1RA0LG_1RF0LE_0RF0RA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_590_22 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LB1RF_1LA0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LD_1RB1LF_1RA0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_590_23 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA1RC_1LA0RE_0RG1RF_---0RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA1LC_1RA0LE_0LG1LF_---0LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_590_24 : ~halts (TM_from_str "1RB1LD_0LC0RA_1LF1LD_0LE---_1LB0LE_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
