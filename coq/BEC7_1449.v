(* BEC7_1449.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1449) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1449_00 : ~halts (TM_from_str "1RB0LB_0LC---_1RE0LD_1LC0RG_1LG0RF_0RE1RC_1LD1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1449_01 : ~halts (TM_from_str "1RB0LB_0RC---_1LD0RF_1LE0RF_0LE0LA_0RD1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC---_1RD0LF_1RE0LF_0RE0RA_0LD1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E A [1] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1449_02 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RE0LD_0LC1LG_0RE0RF_1LA1RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1449_03 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RC_1LB0RG_1LF0RE_0LF0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD0LC_1RB0LG_1RF0LE_0RF0RA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1449_04 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1LC_1LE1LF_1LA1LF_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=11 *)
Lemma bec7_1449_05 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0LE_0LC0RF_1LA1LE_1RG0RD_1RD---") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F G [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1449_06 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0LA_1RE0RF_1RB1RC_---1RE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_0LD0RA_1LE0LF_1LB1LC_---1LE_1LB1RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1449_07 : ~halts (TM_from_str "1RB0LC_1LC0LG_1RE1LD_0RA0LB_1RF1LE_0LC0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1449_08 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD0LC_0RD1RE_0RF1LA_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD0RC_0LD1LE_0LF1RA_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1449_09 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RB1LD_1LC0LA_0RG0RF_1RB0RA_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1449_10 : ~halts (TM_from_str "1RB0LD_0LC1RF_0LD1LD_0LE0LG_1LA1LF_0RF0RA_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1449_11 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RB_0LE1LA_1RA1LF_1RD0LG_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1449_12 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RC_0RE0RA_1LF1RE_0LG0LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LC_0LE0LA_1RF1LE_0RG0RF_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1449_13 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD1LG_0LE0RD_0RC1LF_1LA---_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1449_14 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD0RB_1LE1RC_0RF0LE_0LD1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD0LB_1RE1LC_0LF0RE_0RD1LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1449_15 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RA1LB_1RE1LD_0RF0RE_0LA0RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1449_16 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LC1RD_1RF1LE_---1LA_1RG0RC_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0RC1LD_1LF1RE_---1RA_1LG0LC_1RD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1449_17 : ~halts (TM_from_str "1RB0LD_1LC0RC_1LB1LA_0LE1LD_1RF1LG_0RB0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1449_18 : ~halts (TM_from_str "1RB0LD_1LC0RC_1LB1LA_1LE1LD_1RF0LG_0RF0RB_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1449_19 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1LD_1LA1LD_0RB1RE_0LG0LA_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1449_20 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RE1LA_---1LB_1RF0LE_0RF1RG_1LC1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1449_21 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA0RC_---1LE_1LF0LE_1LG0LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1449_22 : ~halts (TM_from_str "1RB0LD_1RC0LE_0LA0RF_1LG1LE_1LB0LE_0RC1LC_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_1449_23 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1LA_1RE0RD_0LB1LE_1LG0LA_0LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1449_24 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LF1LC_1RC1RF_1RG0LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RF1RC_1LC1LF_1LG0RD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
