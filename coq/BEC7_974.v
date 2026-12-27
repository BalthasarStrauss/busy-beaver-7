(* BEC7_974.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 974) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_974_00 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_---0LE_1LF1RG_0RF0RA_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_974_01 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LF_1LE0LD_0RF0LC_---0RG_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RF_1RE0RD_0LF0RC_---0LG_1LC1RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_974_02 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_1RG1RF_1LB0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_1LG1LF_1RB0RB_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_974_03 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0RC_1LF1LE_0LB---_1RB0LA_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_974_04 : ~halts (TM_from_str "1RB1LE_0LC0LB_1RD1LB_1RE0RD_0LA1LF_---1RG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_974_05 : ~halts (TM_from_str "1RB1LE_0LC0LG_1LD1LB_1RA---_1RF0LE_0RF0RA_0LC0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_974_06 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_---0LF_1RB0RG_0LG0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_974_07 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0RG_1LE1RD_0LF0LE_0RA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LB_1LD0LG_1RE1LD_0RF0RE_0LA1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_974_08 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RA1LD_0LB0RG_1RF1LE_0LG0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_974_09 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RG0LD_0RE0LC_1RF0RB_1RB1RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1LG0RD_0LE0RC_1LF0LB_1LB1LD_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_974_10 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RB_1LA0LD_0RF0LD_0RG1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LB_1RA0RD_0LF0RD_0LG1LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_974_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1LD_0LE0RE_0LA1LF_1RG---_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_974_12 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LE_0LD0RF_0RB0RG_---1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_974_13 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0RC_0LA1LD_1LF1RB_0LG---_0LB0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_974_14 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1RC_1LG0LF_1LB0LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_974_15 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD0RC_0LA1LE_1RF1LD_0LG1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_974_16 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE0LF_1RC0LG_1LA0LA_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_974_17 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LD1LC_1RE0RD_1LF1RD_1LA0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LG_0RD1RC_1LE0LD_1RF1LD_1RA0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F A [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_974_18 : ~halts (TM_from_str "1RB1LF_0LC1RC_1RD0RC_0LE1RC_1LA1LE_0LG0LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_974_19 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_0RF1LC_1LA1LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_974_20 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LE1LD_0LB0RG_1RF0LE_0RF0RA_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_974_21 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG0RD_1LC1RE_0LA0RE_0LB---_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_974_22 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE0LD_0LC1LB_0LF---_1RG1RF_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RE0RD_0RC1RB_0RF---_1LG1LF_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_974_23 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RE0LD_1LB0LD_---0RA_0RG0RE_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1LE0RD_1RB0RD_---0LA_0LG0LE_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_974_24 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RC0LD_1LA1LG_0RB1LF_1RC0LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C [0;0] [0;0] [1] [0] 5000%N. Qed.
