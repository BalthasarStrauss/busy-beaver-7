(* BEC7_1776.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1776) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1776_00 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD0RG_1LA0LE_---0LF_1LG1RC_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD0LG_1RA0RE_---0RF_1RG1LC_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=01 *)
Lemma bec7_1776_01 : ~halts (TM_from_str "1RB0LA_1RC1LD_0RD1LE_1LB0LD_1LA1RF_1RG0RF_1RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D F E [0;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1776_02 : ~halts (TM_from_str "1RB0LA_1RC1LF_0RD---_1RE0RC_1LF1RG_0LB0LF_0LA0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1776_03 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LE1LD_1LA---_1RF1LE_0RG0RF_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1776_04 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LF0LD_1RE1LD_0LF0RE_1RD1LA_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1776_05 : ~halts (TM_from_str "1RB0LB_1LC1LB_1LF1RD_0RD0RE_1LA1RE_1RG---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1776_06 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1RC_1LE0LF_0LA1LD_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1776_07 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1RA_1LB0RG_0LB0LF_1RC---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1LA_1RB0LG_0RB0RF_1LC---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1776_08 : ~halts (TM_from_str "1RB0LC_0RC1RB_0LD1LF_1LE0LC_---1LF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_0RD1RF_1RE0RC_---1RF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1776_09 : ~halts (TM_from_str "1RB0LC_0RC1RF_0LD0RC_1LE---_1RG1LA_1LA0RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1776_10 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RF_1LE0RA_1RB0LE_0RD1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD1LF_1RE0LA_1LB0RE_0LD1LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1776_11 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1LE0LF_1LA0LF_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1776_12 : ~halts (TM_from_str "1RB0LC_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LG_1RC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1776_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LA1LD_1LA0RE_1RD1RF_0LB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_0RA1RD_1RA0LE_1LD1LF_0RB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1776_14 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LD1LB_1LA1RF_0RB1RE_0LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat D E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1776_15 : ~halts (TM_from_str "1RB0LD_0RC1RF_0RD1LG_1LE0RD_0LE1LF_1RC0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_0LD1RG_1RE0LD_0RE1RF_1LC0LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1776_16 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RG_1LE1RC_1LB0LE_---0LA_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1LD0LG_1RE1LC_1RB0RE_---0RA_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1776_17 : ~halts (TM_from_str "1RB0LD_1LC1RA_1LA1LC_0LE1LA_1RF0LG_0RF1RA_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1776_18 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD1LC_1LF1LE_---0LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1776_19 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0LD_1LA1LE_1LG0LC_0RB1LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1776_20 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1776_21 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD---_1LE0RD_0LB1LE_1RE1LG_0RB0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1776_22 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1LA0RF_0RC---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1RA0LF_0LC---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1776_23 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_1LE1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1776_24 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RB1RD_1LE0RG_0LE1LC_1LA1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1LB1LD_1RE0LG_0RE1RC_1RA1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
