(* BEC7_1572.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1572) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1572_00 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA0LC_1LA0LD_0LC0RF_0RG0RE_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1572_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF0LG_1RB0RE_1LC1LA") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1572_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_1RC1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1572_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RE0LE_0RF0LG_1RF1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1572_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LF0RA_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1572_05 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LG1LE_0LF---_1LD0LA_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1572_06 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RE_0LF0LA_0RD0RE_1LC---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1572_07 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_1LB1RF_---1LG_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1572_08 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LF_0LA0RG_1LF---_1LC0LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1572_09 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RC_0LA0LF_1LA1RG_0LE1LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1572_10 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA0LE_1LG0RF_1LG1LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1572_11 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0RC_0LA1RC_1LF0LG_0LG0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1572_12 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RD0LC_0LA0RF_1LC0RD_1RB1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1LD0RC_0RA0LF_1RC0LD_1LB1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1572_13 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LD1LC_1LE---_1RF0LG_0RF1RB_0LE1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1572_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RE_1LB1RA_1LF0RF_1LA0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1572_15 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RB_0LA0LF_1RC0LE_0RG0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LB_0RA0RF_1LC0RE_0LG0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1572_16 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0RE0LE_0LF0RB_1LA0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1572_17 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LE_0LF0RB_0RG0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1572_18 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA0LG_1LG1RB_1LB0LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1572_19 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RF_1LB0LA_1LD0LE_0LA0RF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1572_20 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA1RC_1LF0LF_---1RB_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1572_21 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA1RC_1LF1RC_---1RB_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1572_22 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD0RC_0LA1LD_1LF1LD_0LG---_0LE1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1572_23 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RC_0LA1RB_1LG1LF_0LA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1572_24 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RD0RD_1RE1LD_0LA0RE_0LB1RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
