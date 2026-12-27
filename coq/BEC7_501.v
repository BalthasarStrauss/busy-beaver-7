(* BEC7_501.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 501) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_501_00 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_---1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LB_---1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_501_01 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RD_---0RF_0RG0RF_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LD_---0LF_0LG0LF_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_501_02 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LB_1RB0RF_1RG0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RB_1LB0LF_1LG0LD_1RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_501_03 : ~halts (TM_from_str "1RB0LA_1LB0LC_1LA0RD_0RE1RG_1LC1RF_1RD0RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0RC_1RA0LD_0LE1LG_1RC1LF_1LD0LC_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_501_04 : ~halts (TM_from_str "1RB0LA_1LC---_0RF1LD_0RD0LE_0RB1LA_1RG1RF_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0LF1RD_0LD0RE_0LB1RA_1LG1LF_1RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_501_05 : ~halts (TM_from_str "1RB0LA_1LC0LD_---1LA_1RB1RE_0RF1RD_0RD1RG_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_---1RA_1LB1LE_0LF1LD_0LD1LG_1LD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_501_06 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LA1RD_---1RE_0RB1RE_1LA0RG_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LF_1RA1LD_---1LE_0LB1LE_1RA0LG_0LF0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_501_07 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0RA_1LE1RD_1LF0LE_1RC0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0LA_1RE1LD_1RF0RE_1LC0RE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_501_08 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD0LG_1RG0RE_0RF---_1LA0RE_1LC0LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat G E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_501_09 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_1RE0RF_1RA1LF_---1LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_501_10 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RA_1LE1RD_0RF0LE_0LD1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1LD0LA_1RE1LD_0LF0RE_0RD1RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_501_11 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RG_0RE1RG_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD0LG_0LE1LG_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_501_12 : ~halts (TM_from_str "1RB0LC_0LC1RE_1RD0LD_1LE0RD_0LF1LE_1RC1LG_---1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_501_13 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD1RC_1LE1LG_0LA0LF_0RC---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_501_14 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RG_1LE0RA_0RF0LE_0LA---_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LG_1RE0LA_0LF0RE_0RA---_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_501_15 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RE0LD_0LC1LB_1RA0RF_0RG1RC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LE0RD_0RC1RB_1LA0LF_0LG1LC_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_501_16 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LA_1LE1LA_1RF1LE_1RG0RF_0LC0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_501_17 : ~halts (TM_from_str "1RB0LC_1RC0LF_0LD0RG_1RA1LE_---1LA_1LB0LG_0RC0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_501_18 : ~halts (TM_from_str "1RB0LC_1RC1LA_1RD1RF_1LE0RD_0LB1LE_1LF0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_501_19 : ~halts (TM_from_str "1RB0LC_1RC1LE_1RD1RC_1RE---_1LF0RG_0LF1LB_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RE_1LD1LC_1LE---_1RF0LG_0RF1RB_0LE0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_501_20 : ~halts (TM_from_str "1RB0LD_1LC0LB_0RE1RA_1LB1RD_0RF1RE_1RD0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RB_0LE1LA_1RB1LD_0LF1LE_1LD0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_501_21 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD0LC_0RE1LB_0RF---_1RD1RG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0RD0RC_0LE1RB_0LF---_1LD1LG_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=01 *)
Lemma bec7_501_22 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RD0LC_1LE1RD_1LF0RB_1LC1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LD0RC_1RE1LD_1RF0LB_1RC1RG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_501_23 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD1RG_1LE0LF_---1RA_1LB1LF_0RC0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_501_24 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0RC_0RA1LE_1LG0LF_0LE0LB_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
