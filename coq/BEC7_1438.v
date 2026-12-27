(* BEC7_1438.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1438) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1438_00 : ~halts (TM_from_str "1RB1LC_0LA1LB_1LD---_1RE1LD_0RF0RE_1LG1RF_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1438_01 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0LE_1RA---_0LF0LE_1LA1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=00 d1=01 *)
Lemma bec7_1438_02 : ~halts (TM_from_str "1RB1LC_0LC1RA_1RG0RD_1LE0RA_0LF---_1LB0LF_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LA_1LG0LD_1RE0LA_0RF---_1RB0RF_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A F C [0;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1438_03 : ~halts (TM_from_str "1RB1LC_0LC1RD_---1LA_1RE0RE_1RF1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_---1RA_1LE0LE_1LF1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1438_04 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RB_1LF1RG_0LB0LA_---1RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1438_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0RC_1LA1LF_1RC0RD_1LG---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1438_06 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0RF_---1LB_0LE1RB_0RG1RC_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0LF_---1RB_0RE1LB_0LG1LC_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1438_07 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RB_1RF1RB_1RG0LF_0RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1438_08 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LA0RD_1RE1RC_1LF1RG_0LA0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_1RA0LD_1LE1LC_1RF1LG_0RA0RF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1438_09 : ~halts (TM_from_str "1RB1LC_1LC1RE_1RD1LB_---0RA_0RF0LD_1LG0RE_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LE_1LD1RB_---0LA_0LF0RD_1RG0LE_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1438_10 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD0LG_1RE---_1RF1RE_1LA0RB_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LB_0LD0RG_1LE---_1LF1LE_1RA0LB_0RC0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1438_11 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RF_0LG1RE_---0LA_1RA1RD_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1438_12 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_0LE1LC_0LF0RE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1438_13 : ~halts (TM_from_str "1RB1LC_1RC1RC_0RD1RF_1RE---_0LC1RD_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LC_0LD1LF_1LE---_0RC1LD_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1438_14 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LC_1LA0LE_1RA0LF_1RD1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1438_15 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD0RC_0LD1LE_1RE1RF_0LA0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_1RD0LC_0RD1RE_1LE1LF_0RA0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1438_16 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RD1LB_1LF0RE_1RC0RD_0LB0LA_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1438_17 : ~halts (TM_from_str "1RB1LD_1LC1RF_---1LD_0LE1LG_1RF0LE_0RF1RA_1RG0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1438_18 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LD1LB_1LE0LD_1LA1LG_1RB0RF_---0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1438_19 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1LE_0LD1LC_1RF0LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1438_20 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_1LF1LE_0LB---_1LG0LA_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1438_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LA1RF_0LG1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1438_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF0LG_1RB1LG_1RC1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1438_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1RB0LF_1LG1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1438_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LC0LE_1LF0LG_1LA0RB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
