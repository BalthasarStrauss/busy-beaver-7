(* BEC7_246.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 246) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_246_00 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_0RC0LE_1LA0LG_1RC1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_246_01 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0LF1LE_0RA---_1LG0LB_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=11 *)
Lemma bec7_246_02 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RF_1LG0LE_0RF0LD_1RE0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LF_1RG0RE_0LF0RD_1LE0LB_1RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B D G [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_246_03 : ~halts (TM_from_str "1RB1LE_0LC0RB_0RF1RD_1RE1RA_1LA0LF_1LG1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_246_04 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RD1LA_1RA---_1LA0LF_0LE0LG_1RD0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_246_05 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_0RB0RD_0LC0LF_0LG1RC_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_246_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0LA0LD_1LD0LE_1RG0RB_1RE0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [0;0;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_246_07 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD1RB_1RE---_1LF0RG_0LF0LA_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1LD1LB_1LE---_1RF0LG_0RF0RA_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_246_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD1RG_1LE1RD_0LF0LE_0RA1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD1LG_1RE1LD_0RF0RE_0LA1RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_246_09 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RB_1LA---_0LA1LE_1RC0LG_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_246_10 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RC_1LA0RB_1RD0LE_1LC0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LC_1RA0LB_1LD0RE_1RC0LG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_246_11 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_0LE1LG_1LA0RC_1RA0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_246_12 : ~halts (TM_from_str "1RB1LE_1LC1LF_1RA1LD_0LE---_0RB1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_246_13 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RD0LA_1LF0LE_1LB1LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_246_14 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RF0LA_1LF0LE_1LG0LA_1LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_246_15 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD0RB_0LG0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_246_16 : ~halts (TM_from_str "1RB1LF_0LB0LC_1RD1RG_1RE---_1LA0RF_1LC1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB0RC_1LD1LG_1LE---_1RA0LF_1RC1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_246_17 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA0LC_0RE0RF_0RF---_1LC0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LD_1RA0RC_0LE0LF_0LF---_1RC0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_246_18 : ~halts (TM_from_str "1RB1LF_0LC1RF_1LD0RB_1LE1RD_0RA0LE_1RC0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LF_1RD0LB_1RE1LD_0LA0RE_1LC0LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_246_19 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RB_0LD0LE_1LE1RA_0LA0LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_246_20 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LF1LC_1LA1LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_246_21 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD1RC_1LD0LE_0LF1LE_1LA0LG_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_246_22 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1RG_0RE---_1LF0RE_0LF0LA_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1LG_0LE---_1RF0LE_0RF0RA_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_246_23 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RD1LC_0RE0RD_1LA0RG_0LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_246_24 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_1RE1LD_---1RF_1LA0LA_1RC0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
