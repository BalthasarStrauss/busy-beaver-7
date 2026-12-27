(* BEC7_1723.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1723) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1723_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD1LD_0LE0RC_0LA1LF_1LG0LA_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1723_01 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RC_1RA1RE_1LF0RE_0LF1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD1LC_1LA1LE_1RF0LE_0RF1RG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1723_02 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD---_1RE0RG_1LF0RE_0LF0LA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD---_1LE0LG_1RF0LE_0RF0RA_0RC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1723_03 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD1RE_1RE---_1LF0RE_0LF0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD1LE_1LE---_1RF0LE_0RF0RA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1723_04 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RG_0LE---_1RG1LF_1LE0LB_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1723_05 : ~halts (TM_from_str "1RB1LA_1RC1RC_0RD0RF_1LE1RD_0LA0LE_0RD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_0LD0LF_1RE1LD_0RA0RE_0LD1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1723_06 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC0LA_1RE0RF_0LF---_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC0RA_1LE0LF_0RF---_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1723_07 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD---_1LE1RD_0LA0LE_---0RG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD---_1RE1LD_0RA0RE_---0LG_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1723_08 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD1RC_1LE0RD_0LE0LA_---0RG_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD1LC_1RE0LD_0RE0RA_---0LG_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1723_09 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE0LG_1RF0LF_1RC1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1723_10 : ~halts (TM_from_str "1RB1LC_0LB0LC_1RD1RG_0RE1LD_1RF1RE_1LA---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB0RC_1LD1LG_0LE1RD_1LF1LE_1RA---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1723_11 : ~halts (TM_from_str "1RB1LC_0LC0LE_---1LD_1LA0RG_1LF1LE_1RD0LE_0RD1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E G D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1723_12 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LD0LB_1LA0LF_1RD---_1RG0LF_0RG1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1723_13 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RB_1LE0LF_0LG1RA_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1723_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LD_1LE1LD_0LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1723_15 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA1LB_---0RE_0RD1RF_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1723_16 : ~halts (TM_from_str "1RB1LC_1LC1RA_1LA0LD_0RE0LC_1RE0RF_1RA0RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LA_1RA0RD_0LE0RC_1LE0LF_1LA0LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1723_17 : ~halts (TM_from_str "1RB1LC_1RC0LF_0LD0RG_1RA1LE_---1LA_1LB0LG_0RC0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1723_18 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1LD_0LE0RD_0LC---_0RG0RB_1LG0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1723_19 : ~halts (TM_from_str "1RB1LC_1RC1LB_1RD0LC_1LA0LE_1RF0LE_0RF1RG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1723_20 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LD0LD_1RE1LC_0LF0RE_1RA0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1723_21 : ~halts (TM_from_str "1RB1LD_0LC---_1LA1RC_1RE0LE_0LF1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1723_22 : ~halts (TM_from_str "1RB1LD_0LC0RA_0LF1LD_0LE---_1LB0LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1723_23 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1RF_0RE1RD_1LF1RA_1LG0LF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1LF_0LE1LD_1RF1LA_1RG0RF_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1723_24 : ~halts (TM_from_str "1RB1LD_0RC0LB_0LD1RE_1LB1RD_0RF---_1LD0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_0RD1LE_1RB1LD_0LF---_1RD0LG_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.
