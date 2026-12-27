(* BEC7_568.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 568) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_568_00 : ~halts (TM_from_str "1RB1LC_0LB1LC_1RD1RG_---1RE_0RF1RC_1LA1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RC_1LD1LG_---1LE_0LF1LC_1RA1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_568_01 : ~halts (TM_from_str "1RB1LC_0LC1RA_---1RD_1LE0RD_0LE1LF_1RF1RG_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LA_---1LD_1RE0LD_0RE1RF_1LF1LG_0LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_568_02 : ~halts (TM_from_str "1RB1LC_0RC1RD_0LC1LA_1RE0RG_0RF1RG_1LC0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LD_0RC1RA_1LE0LG_0LF1LG_1RC0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_568_03 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB0LE_1RF1RA_1LD1LE_---0RG_0RF1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_568_04 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD---_1LA0LC_1RF1LE_0RG0RF_0LA0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_568_05 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD1LG_0RB1LD_1RF0LE_0RF1RB_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_568_06 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD1LG_0RB1LD_1RF0LE_0RF1RB_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_568_07 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD1RB_0LE1LD_1RF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_568_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LD_0LE1LD_0LF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_568_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LG_0LE---_1RF1LE_0RB0RF_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_568_10 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LE_0LF1LE_---1LD_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_568_11 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_1RE1LA_1RC0LF_1LE1LF_0RC1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_568_12 : ~halts (TM_from_str "1RB1LC_1RC0RB_0LD0LG_1LE0LA_0LF1LE_1RA---_0LD0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_568_13 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RG_1LA0LE_1LD0LF_0LD0RF_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_568_14 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD0RE_1LA1RG_1LF1RE_0LA0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LD_0LD0LE_1RA1LG_1RF1LE_0RA0RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_568_15 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD0RE_1LB0RG_0LB1RF_1RA---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD0LE_1RB0LG_0RB1LF_1LA---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_568_16 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_1LF1RE_0LG0RF_0LD---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_568_17 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_1LF0RE_0RF0LG_0LD---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_568_18 : ~halts (TM_from_str "1RB1LD_1LC0LG_0RC1RD_1LF1LE_1RC0LE_---1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_568_19 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LE1LD_1LA0LA_1RA1LF_---0LG_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_568_20 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RF_1RF1LE_0LD1LD_0RG0LA_1RA0RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_568_21 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_1LF1LE_0LB---_1RG0RG_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_568_22 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1LC_1RG1LF_1LE1RB_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_568_23 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RE_1LE1LC_0RC0LF_1LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_568_24 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RC_0LA1LE_1LF0LB_0LA1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.
