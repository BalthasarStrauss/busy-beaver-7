(* BEC7_1193.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1193) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1193_00 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RB_1LF0LE_0LD1RD_1LG1LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LB_1RF0RE_0RD1LD_1RG1RC_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1193_01 : ~halts (TM_from_str "1RB0LB_0LC1LG_1LD1LC_1RE0LC_0LA0RF_0RE1RD_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1193_02 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_1LB1LC_1RA1LF_---1LG_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1193_03 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LE0LD_1LB---_1RF0LE_0RF0RG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1193_04 : ~halts (TM_from_str "1RB0LB_1RC1LA_0LC1RD_1RE---_1LB0RF_1RG1LF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_0RC1LD_1LE---_1RB0LF_1LG1RF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1193_05 : ~halts (TM_from_str "1RB0LC_0LA1RG_1LD0LG_1RE1LA_1RF1LE_0LD0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1193_06 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1LD_1LA1LF_0RB1RA_0LG---_1LD1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1193_07 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RB1LD_1LE1RD_1LC0LG_1RA0RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1193_08 : ~halts (TM_from_str "1RB0LC_0RC---_0LD0LF_1LE0LF_0LA0LB_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1193_09 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1RC_1LE1LF_0LA0LB_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1193_10 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LG_1RE1LD_0LF0RE_1RD1LA_1LF1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1193_11 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD1LG_1LE1LG_0LA0LF_0RC---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1193_12 : ~halts (TM_from_str "1RB0LC_1LA---_0RD1RC_1LE1RD_0LF0LE_1RG1LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1193_13 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA1LD_1LA0RG_0RA1RF_---0RA_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA1RD_1RA0LG_0LA1LF_---0LA_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1193_14 : ~halts (TM_from_str "1RB0LD_1LC1LE_0RF1RA_---1LE_1LB0LA_0LB1RG_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1193_15 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LD0LC_0RE0LB_0RF---_1RG1LF_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_0RD0RC_0LE0RB_0LF---_1LG1RF_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1193_16 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RA0LB_0LF1LE_0RE1LA_0LG---_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1193_17 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1LD_0LC0LE_1RF1LE_0RG0RF_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1193_18 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD---_0RE0RD_0LF1LF_1LG0LA_0LB1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1193_19 : ~halts (TM_from_str "1RB0LD_1RC1LF_0RD0RC_0LE0RB_1LA---_1LB0LG_1LF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1193_20 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_0LF1RA_0LA1RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_0RF1LA_0RA1LB_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_1193_21 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA---_1LA0LE_0LD1LF_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1193_22 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_0LG0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1193_23 : ~halts (TM_from_str "1RB0LE_0LC1LF_0LA1RD_1LA---_1LA0LD_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1193_24 : ~halts (TM_from_str "1RB0LE_0LC1LF_1LD1LB_0LE0LB_1RF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
