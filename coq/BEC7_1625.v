(* BEC7_1625.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1625) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1625_00 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RA0LD_0RB1LE_1LC0RB_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1625_01 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RC_1RE1LA_1RC1LE_1LD0LG_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1625_02 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD---_1LE0RD_0LE1LF_1RG1RD_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD---_1RE0LD_0RE1RF_1LG1LD_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1625_03 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RE_1LE1RG_0RB0LA_1LE0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LE_1RE1LG_0LB0RA_1RE0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1625_04 : ~halts (TM_from_str "1RB0LF_1LB0LC_0LD0RC_1RE1LA_1RC1LE_1RE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1625_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD1LC_1RA0LE_0RB0LC_1LA1LG_---0RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1625_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD1LD_0LB1LB_0RG1RA_1LA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1625_07 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LC_1LB1LE_1RB0RF_0RD0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LD0RC_1RB1RE_1LB0LF_0LD0LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_1625_08 : ~halts (TM_from_str "1RB0LF_1LC1RC_1RE0RD_0LF0RC_1RD---_1LD0LG_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C E [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1625_09 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LA_1RE1LF_0LC0RE_1LG0LD_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1625_10 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LB_1RE0RC_0LA1LB_0RG1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1625_11 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD---_1LE0RE_1LA0RG_0LA0LC_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD---_1RE0LE_1RA0LG_0RA0RC_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1625_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LA0LC_1LA1LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1625_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_1LG1LA_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1625_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LG_1LA1LE_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1625_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LG_1RA1LE_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1625_16 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD1RE_1RE1RA_1LA0RB_0LG1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD1LE_1LE1LA_1RA0LB_0RG1RE_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1625_17 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA1LD_1LE1LB_0RB0LF_1LG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1625_18 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LE1LA_1RF---_1LB0RF_0RB0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1625_19 : ~halts (TM_from_str "1RB0LG_0LC1RB_0LD1LC_1RE1LE_1RF1LA_1LC0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_1625_20 : ~halts (TM_from_str "1RB0LG_0LC1RG_1LD1LC_1LE---_0LF0LE_1LA1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G A [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1625_21 : ~halts (TM_from_str "1RB0LG_0RC1RC_0LD1LC_1RE1LE_1RF1LA_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1625_22 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RE1LA_---1LB_1RF1LE_0LC0RF_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1625_23 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RD1LA_1RE0RD_1LF1RD_1LC0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_1LD1RA_1LE0LD_1RF1LD_1RC0RF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_1625_24 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RB_1RE1RF_1LF1RE_0LA0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LB_1LE1LF_1RF1LE_0RA0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F A [1;0] [0;0] [1] [1] 5000%N. Qed.
