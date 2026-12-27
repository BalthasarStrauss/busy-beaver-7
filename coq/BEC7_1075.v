(* BEC7_1075.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1075) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1075_00 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RA_0LE0RE_0RF1LE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LA_0RE0LE_0LF1RE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1075_01 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RF_1LB1LA_---0LC_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1075_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RC_0LE1LD_1LB0LF_---1LG_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1075_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF0LG_1LB0RE_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1075_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0RE_0LF1LE_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1075_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1RC0LF_---1LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1075_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1LF0LG_1LG---_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1075_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RF0LE_1RD0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1075_08 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RE_---1LE_0LF0RC_1LG0LB_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G E C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1075_09 : ~halts (TM_from_str "1RB1LE_0LB1RC_0LD1RC_0RF1RE_1LA0RD_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1LC_0RD1LC_0LF1LE_1RA0LD_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1075_10 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RA_1LB1RD_1RF0RG_1RD0RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LA_1RB1LD_1LF0LG_1LD0LE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1075_11 : ~halts (TM_from_str "1RB1LE_0RC0RF_0RD---_1LE1RF_1LA0LE_1RD0RG_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_0LD---_1RE1LF_1RA0RE_1LD0LG_1LD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1075_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_0RD0RB_1LD0LE_0LA1LF_0RC1LA_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1075_13 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA---_1LF0LF_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1075_14 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RA1LD_0LB0RE_1RF1LE_0LG0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1075_15 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RE1LD_0RA0LB_1RF1LE_0LC0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1075_16 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LE1LD_1LC0LB_1RF0LE_0RF1RD_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1075_17 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RD0RC_1LA0LG_0LF---_0RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1075_18 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RD_1LA0LE_1LD0LF_0RB0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1075_19 : ~halts (TM_from_str "1RB1LF_0LC1LD_1RC1LB_1RA0LE_0LD---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1075_20 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0RB_1LE1RC_0RE1RA_1LE0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD0LB_1RE1LC_0LE1LA_1RE0RF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1075_21 : ~halts (TM_from_str "1RB1LF_1LB1LC_1LA1LD_1RE0LD_0RE1RC_0LG---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1075_22 : ~halts (TM_from_str "1RB1LF_1LC---_0RG1RD_1RG0LE_1LD1LF_1LD1LG_1LA0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1075_23 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LD0LB_1RE1LC_1RF0RF_0LA0RE_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1075_24 : ~halts (TM_from_str "1RB1LF_1LC1LE_1RD1LC_1RE0RD_0LF1LC_0LA1LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
