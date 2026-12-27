(* BEC7_888.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 888) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_888_00 : ~halts (TM_from_str "1RB0LC_1RC0RA_0LD1RE_0RA1LD_0RF0RE_0RG---_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_0RD1LE_0LA1RD_0LF0LE_0LG---_1RC0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D [1;0] [0;0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_888_01 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RF_1LA1RG_1RF---_1LG1RF_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LF_1RA1LG_1LF---_1RG1LF_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_888_02 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA1LB_1LE---_1RF0LD_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_888_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LE0RD_1LA0RE_1LD0LG_0RB1LA_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_888_04 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD1LC_1LE1LA_1RF---_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_888_05 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_1LC1LE_1LA---_1LB1LF_0RC0RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_888_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_0LF1RF_1RB0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_0RF1LF_1LB0LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_888_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_1RG1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_1LG1RG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_888_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LF1LC_1RC1RF_0LG0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RF1RC_1LC1LF_0RG0RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_888_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA---_0LA1LE_1LA0RG_1LG1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA---_0RA1RE_1RA0LG_1RG1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_888_10 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_0RF1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_888_11 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE1LD_1RA1LG_1LA0RB_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_888_12 : ~halts (TM_from_str "1RB0LE_0LC1RB_0LD1LC_1RE1LG_1RF0LF_1LC0RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_888_13 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LB_0RB---_0LF1LF_1RG1LF_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_888_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD---_1LA0LC_0RF0RE_1LC1RE_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_0RD---_1RA0RC_0LF0LE_1RC1LE_0LG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_888_15 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LF_1LA1RC_1LD0LA_1RD0RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RF_1RA1LC_1RD0RA_1LD0LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_888_16 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1LE1LF_1LA1LG_0RB1RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_888_17 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LG1LD_1LE1LB_1LA1LE_0RB1RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_888_18 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LC_1LE1LG_1LA1LE_0RB1RA_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_888_19 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1RC_1LA0RC_0LA1LD_1RG1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1LC_1RA0LC_0RA1RD_1LG1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_888_20 : ~halts (TM_from_str "1RB0LE_1LC1LD_---0LD_1RA1LB_1RF1LE_1RG0RF_1LC0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_888_21 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_1LA0RC_0LB1LD_0LA1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1LC_1RA0LC_0RB1RD_0RA1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_888_22 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RG_0RE1RC_1LF0RE_0LF1LG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LG_0LE1LC_1RF0LE_0RF1RG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_888_23 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0LG_1LD1LE_1LA1LC_0RB1RA_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_888_24 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RA_1LB1LD_1LA1LF_---1LA_0RB1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
