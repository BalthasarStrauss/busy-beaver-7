(* BEC7_1623.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1623) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1623_00 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LD0LC_1LE0RG_1RF---_1LA0LG_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1623_01 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LA1LD_1LA0RG_0LC1RF_1RB---_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_0RA1RD_1RA0LG_0RC1LF_1LB---_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1623_02 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1RC_1LE0LF_0LA0LB_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 1000%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1623_03 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1RA_1RE1LG_1LB1RD_1LE0LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_0LD1LA_1LE1RG_1RB1LD_1RE0RB_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1623_04 : ~halts (TM_from_str "1RB0LC_1LA0LE_0RD0RC_1LE1RC_0LB0RF_1RD1RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_0LD0LC_1RE1LC_0RB0LF_1LD1LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1623_05 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA0LB_---1LE_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1623_06 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA1LG_1RE1LD_0LF0RE_0RD0LA_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1623_07 : ~halts (TM_from_str "1RB0LC_1LA1RC_1LD0RC_0LE1LD_0RB1LF_---1LG_1RD0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1623_08 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RE0LD_0LC1LB_1RA0RF_1RG1RC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LE0RD_0RC1RB_1LA0LF_1LG1LC_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1623_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LA1LD_1LA0RF_0LC1RA_1RD1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_0RA1RD_1RA0LF_0RC1LA_1LD1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1623_10 : ~halts (TM_from_str "1RB0LD_0LC0LF_0LD1RC_0LE1LB_1RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1623_11 : ~halts (TM_from_str "1RB0LD_0LC1RF_---1LD_1LE0LA_1RB0RG_0RF0RE_---1RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1623_12 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RC_1RE0RA_1LF0RE_0LF0LG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LC_1LE0LA_1RF0LE_0RF0RG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1623_13 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RA_1LA1LG_0RB1RF_1LG---_0LA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1623_14 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD---_1LA0RE_1RF0RE_1LF1LG_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD---_1RA0LE_1LF0LE_1RF1RG_0RG1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1623_15 : ~halts (TM_from_str "1RB0LD_1LC---_0LD1RD_0RE0LC_0RF1RD_1LB1RG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_0RD1LD_0LE0RC_0LF1LD_1RB1LG_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1623_16 : ~halts (TM_from_str "1RB0LD_1LC---_1RD1LC_1RE0RD_0LF0RB_0LG1LF_0LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1623_17 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RD1RC_1LE1RA_1LF0RG_1RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0LD1LC_1RE1LA_1RF0LG_1LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1623_18 : ~halts (TM_from_str "1RB0LD_1LC1LA_1RE1LA_1RE0LG_1RF1LE_0LC0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1623_19 : ~halts (TM_from_str "1RB0LD_1LC1LD_---1LA_1LB0LE_1RF1LG_0RD0RF_1LE0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1623_20 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RD0LC_1LB1RE_1LF1RF_1RG0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LD0RC_1RB1LE_1RF1LF_1LG0LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1623_21 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LA0RF_1LF1LE_1RD0LB_0RC---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1623_22 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LD1RF_1LE0LA_1LB1LG_0RC0RF_---1LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F C [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1623_23 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RF_0LE1LC_1LB0RA_1RB0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1623_24 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0LC_1LE0RD_0LB1LE_---1LG_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.
