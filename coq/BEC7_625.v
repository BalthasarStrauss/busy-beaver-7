(* BEC7_625.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 625) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_625_00 : ~halts (TM_from_str "1RB1LF_0LC0RF_1RA0RD_1LE1RD_0LC0LE_1LC1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LF_1LA0LD_1RE1LD_0RC0RE_1RC1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_625_01 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LC_0LE0RD_0LA1RE_1LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_625_02 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LG_1LE---_1RA1LC_1LA0LA_1RA0LF") c0.
Proof. solve_bec7_vm 1000%N 0%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_625_03 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LE_1LD1RC_0LF1LF_1LA0RG_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_625_04 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0RB_1LE0LG_1LF1LE_0LA0LF_---1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C D [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_625_05 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_0LB1LC_1RA1LA_1RC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_625_06 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LB1RD_1RC0RE_1RD0RG_1LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1RB1LD_1LC0LE_1LD0LG_1RA0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F A [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_625_07 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_1LE1RD_---0LF_1LA0LD_1RC0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_625_08 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD0RC_1LE1RF_0LG0LD_0LA1LA_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_625_09 : ~halts (TM_from_str "1RB1LF_1RC0RF_1RD0RG_0RE1LB_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LF_1LD0LG_0LE1RB_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_625_10 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RC_1LE1RD_0LA0LE_---1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD1LC_1RE1LD_0RA0RE_---1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_625_11 : ~halts (TM_from_str "1RB1LG_0LC---_1RD0RC_0RE0RD_1RF0RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LD0LC_0LE0LD_1LF0LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_625_12 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD0LD_1LE---_0LF1LE_1RA1LA_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_625_13 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LA1LC_0LE0RD_0RF0LA_1RB0LB_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_625_14 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1LC_1RE0LG_---1RF_0LA0RF_0LE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat C F C [1;0] [0;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_625_15 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1LG_1LE---_1RA0LF_1RA1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=10 *)
Lemma bec7_625_16 : ~halts (TM_from_str "1RB1LG_0RC1LD_0RD0RB_0LE1RC_1LF0RE_0LF1LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RD_0LD0LB_0RE1LC_1RF0LE_0RF1RA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C F F [0] [0] [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_625_17 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1LC_1RE0LD_0RE0RF_1LA1RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_625_18 : ~halts (TM_from_str "1RB1LG_1LB1RC_1LD1LC_1RE0LD_0RE0RF_1LA1RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_625_19 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LD1RD_0LA1LE_1RF0LE_0RF0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_625_20 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1LE0LA_0LF0RB_1RA0LG_1LA0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_625_21 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LA0LC_1RE1LD_0LF0RE_0RD0LA_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_625_22 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LF1LD_1RE1LD_1RC0RE_0LA0LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_625_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0RF1LE_1RB1LE_0LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_625_24 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0RF1RE_1RB1LE_0LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
