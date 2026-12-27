(* BEC7_1440.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1440) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1440_00 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RB_1RF1LE_1LG0RA_1LA0LC_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1440_01 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RB_---0LE_1LG1RF_1LA0LF_0LF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1440_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RB_0LF1LE_1LG1LC_1LA0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1440_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0RG_1LE1RD_---0LF_1LA0LD_0LA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1440_04 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD1LG_0LB0RD_---0LF_1LB0LA_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1440_05 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RC_0LE1LB_0LA1LE_0LE0LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1440_06 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD1LG_1LE0RC_0LE1RF_1LA0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD1RG_1RE0LC_0RE1LF_1RA0LC_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1440_07 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1RC_1LE0RC_1RB1RA_---0LG_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD1LC_1RE0LC_1LB1LA_---0RG_0RF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1440_08 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_0LE0LG_0RB---_1RB1LF_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1440_09 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LF0LD_0LE---_0RB0RE_1LA1LF_0LE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat F E B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1440_10 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RB_0LE0RG_1RA0LF_1LE1LF_0LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1440_11 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE1LF_1RF1LC_0LA0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1440_12 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD1LC_1RE0RD_0LF1LC_0LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1440_13 : ~halts (TM_from_str "1RB1LG_1LB1RC_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1440_14 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RD1LC_1LA0RD_0RF1LF_0RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1440_15 : ~halts (TM_from_str "1RB1LG_1LC1LC_0LG1LD_1RE1LD_0RF0RE_0LB1LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1440_16 : ~halts (TM_from_str "1RB1LG_1LC1LC_0LG1RD_1RE1LD_1RF0RE_0LB1LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1440_17 : ~halts (TM_from_str "1RB1LG_1LC1LC_1LD1LC_1RE0LD_0RE0RF_1LA1RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1440_18 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LG1RB_1RE1LD_1RF0RE_0LF1LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1440_19 : ~halts (TM_from_str "1RB1LG_1RC---_0LC1LD_0LG0LE_1RF0LE_0RF0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1440_20 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RD_1RE1RD_1LF0RE_0LF0LA_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LD_1LE1LD_1RF0LE_0RF0RA_0LF1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1440_21 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD1LC_0LB0RD_1LF1RE_---0LG_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1440_22 : ~halts (TM_from_str "1RB1LG_1RC0LG_1RD---_1RE1LD_0LF0RE_1RD1LB_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1440_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RC_1LE1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1440_24 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD1LC_0LB0RD_0LF---_1LF0LG_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
