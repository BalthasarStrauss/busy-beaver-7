(* BEC7_1289.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1289) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1289_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LG0RF_1LA0RE_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1289_01 : ~halts (TM_from_str "1RB1LD_1RC---_0LD0LE_0LA1LC_1RF1LE_0RG0RF_1RC0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1289_02 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_1LF1LE_0LB---_1LG0LA_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1289_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RC_1LA0RE_1LG1LF_1RF0LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1289_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1LA1RD_1LB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1289_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1LF0LG_1LB1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1289_06 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1LF0LE_1LB0RD_0LG---_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1289_07 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0RG1LE_0LF1LG_0RD---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1289_08 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1RF1LE_1LD0LG_---0LB_1LB1RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1289_09 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA---_1RG0RE_1LF1RE_0LD0LF_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA---_1LG0LE_1RF1LE_0RD0RF_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1289_10 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1LF_1RE0LD_0LB1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1RF_1LE0RD_0RB1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1289_11 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LC0LD_---1LA_1LF0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_0RC0RD_---1RA_1RF0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1289_12 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RE0RB_1LA1LB_0RC1RF_1RA0RG_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B F G [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1289_13 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RC1RD_1RB0LA_1LF1RE_1LA0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1289_14 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RF0LD_0LE0LG_1LA0RC_---1RA_1RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1289_15 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_0LE0LG_1LA0RC_1RA0RF_1RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1289_16 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LF0LD_0LE0LG_1LA0RC_1RA0RB_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1289_17 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RA0LD_1LB0LC_1RF0RF_---0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LA0RD_1RB0RC_1LF0LF_---0LG_0RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1289_18 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RD1LB_0RD1RE_1LF0RA_---0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1289_19 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RE_0LA1LB_1RC0LE_0RG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LE_0RA1RB_1LC0RE_0LG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1289_20 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD0RC_0LA1LD_1LF1RD_0LG---_0LB0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1289_21 : ~halts (TM_from_str "1RB1LF_0LC---_0LC0LD_1RE1RG_0RF1RA_1LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RC0RD_1LE1LG_0LF1LA_1RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1289_22 : ~halts (TM_from_str "1RB1LF_0LC0LB_1RD0RD_1RE1LD_0LA0RE_0LB0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1289_23 : ~halts (TM_from_str "1RB1LF_0LC0LD_1LE1LD_0LB0RF_1RA---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1289_24 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LD1LB_1LE1LB_1RD---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
