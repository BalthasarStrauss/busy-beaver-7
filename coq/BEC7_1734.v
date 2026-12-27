(* BEC7_1734.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1734) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1734_00 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_1LE1LF_---1LA_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1734_01 : ~halts (TM_from_str "1RB0LF_0RC1RD_0LC1LA_1LE0RE_1LF1RE_---1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_0RC1RA_1RE0LE_1RF1LE_---1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1734_02 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0LB_0RE0RG_1RC1LB_0LA1RC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0RB_0LE0LG_1LC1RB_0RA1LC_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1734_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA1LD_0LE1LB_0LF---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1734_04 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1734_05 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RC_1RD1LE_1LG0LA_0LB1RC_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1734_06 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD1LE_0LA1LC_1RB1LE_0RG---_1LF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1734_07 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1RE_1LA0LG_1LE1RC_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1734_08 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_1RC1LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1734_09 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LF0LA_0LG1LA_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1734_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RG_1LE1RD_0LA0LE_1LA0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD1LG_1RE1LD_0RA0RE_1RA0LB_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E A [0] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1734_11 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RB_1LE1RD_0LA0LE_---1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1LB_1RE1LD_0RA0RE_---1RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1734_12 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_0LE0RD_1RC1LF_---0LA_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0101 *)
Lemma bec7_1734_13 : ~halts (TM_from_str "1RB0LG_0RC0LD_0RD0RC_1LE0LA_1LF0LG_1LA1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1734_14 : ~halts (TM_from_str "1RB0LG_1LC0LB_1RD1LA_1RE1LD_0LF0RE_0RC1LC_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1734_15 : ~halts (TM_from_str "1RB0LG_1LC0LD_0LF1LA_1RE1LD_0RB0RE_1RB1LF_1RF---") c0.
Proof. solve_bec7_vm 1000%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1734_16 : ~halts (TM_from_str "1RB0LG_1LC0LE_---1LD_1LA0RB_1RF1LE_1RB0RF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1734_17 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_0LC0LA_0RF---_1RA0RC_0RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_0RC0RA_0LF---_1LA0LC_0LF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1734_18 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RF1LD_0LE---_0LB0LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1734_19 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_0RB1LB_0RC1RA_1RD---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1734_20 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF1LD_0RB1LB_0RC1RA_---1LE_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1734_21 : ~halts (TM_from_str "1RB0LG_1LC1LG_---0LD_1RE1LA_1RF1LE_0LD0RF_1LD0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1734_22 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RC_0RE0RG_1LF0RE_0LF0LA_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LC_0LE0LG_1RF0LE_0RF0RA_0RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1734_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1734_24 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RF1LE_---0LA_0LA1RA_1LD1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
