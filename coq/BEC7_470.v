(* BEC7_470.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 470) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_470_00 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA1LB_1LE---_0LF0LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_470_01 : ~halts (TM_from_str "1RB0LD_1RC0RC_0LD1RC_1RG1RE_1LF0RE_0LF1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_0RD1LC_1LG1LE_1RF0LE_0RF1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_470_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA0RE_0LF1RG_1LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA0LE_0RF1LG_1RC1LB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_470_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1LF_1RG1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1RF_1LG1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_470_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD1LC_1RG0RE_1LA0LE_0RB---_0LC0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F G [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_470_05 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_1LG1LF_1RC1LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_470_06 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LD1RD_1LA1LE_1LF1LD_0LB---_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_470_07 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LG_0LA0RD_1RF---_0LC0LF_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_470_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1LE0LG_1LA1LE_0RB1RA_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_470_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1LD_1LE1LG_1LA1LC_0RB1RA_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_470_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA1LD_1RA1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_470_11 : ~halts (TM_from_str "1RB0LE_1RC0LF_0RD1LF_1LE1LG_0LA1LD_0RG0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_0LD1RF_1RE1RG_0RA1RD_0LG0LB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_470_12 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RA0LA_1RF1LG_0RG---_1LF1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_470_13 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LB0LF_1LG1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_470_14 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LG_1RC0LE_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_470_15 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0LF_1LA1LE_---1LB_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_470_16 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RD_1LA0RC_0LF0RA_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_470_17 : ~halts (TM_from_str "1RB0LF_0LC0LD_1LD0RC_0LE1LD_1RF1LA_1RC0LG_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_470_18 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RE1LD_0LB1RA_1RG1RF_0RE0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1LE1RD_0RB1LA_1LG1LF_0LE0LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_470_19 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA1LD_0RB1LB_0RB1RA_1LA1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_470_20 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE1RD_1RE1RC_1LA0RD_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE1LD_1LE1LC_1RA0LD_0RA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_470_21 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1LF_1RE1RB_0LA0RE_1RE1LG_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_470_22 : ~halts (TM_from_str "1RB0LF_1RC0LA_0LD0RC_0RE1LE_0LA1LE_1LC1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_470_23 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RB_1RA0LE_0LD1LC_---1RD_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LB_1LA0RE_0RD1RC_---1LD_1LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_470_24 : ~halts (TM_from_str "1RB0LG_0LC---_1LD1LC_1RE0LC_0LA0RF_0RE1RD_1LB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
