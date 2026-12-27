(* BEC7_616.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 616) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_616_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1LF_0LA1LB_1RF---_1LC0LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_616_01 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RA_1LA0RC_0LA0LF_---0LG_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LA_1RA0LC_0RA0RF_---0RG_0LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_616_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1LG_1LE1LE_1LA1LC_0RB1RA_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_616_03 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1RE1LF_1LF1LA_0LA1LG_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_616_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD1RD_0RF1LE_0LD0LE_1RG0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD1LD_0LF1RE_0RD0RE_1LG0LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G E E (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_616_05 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RA_1LA0RF_0LA1LD_1RD1RC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LA_1RA0LF_0RA1RD_1LD1LC_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_616_06 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA0LE_1LG0RF_1LE---_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_616_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD1LC_1RA0LE_0RB0LC_1LA0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_616_08 : ~halts (TM_from_str "1RB0LF_1LC1LE_0LD0LB_0LE---_1RA0LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_616_09 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LC_1LE1RE_1LB1RF_---0RG_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LD0RC_1RE1LE_1RB1LF_---0LG_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_616_10 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RD0LC_1RE0RG_1LA0RD_1RB---_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_0LD0RC_1LE0LG_1RA0LD_1LB---_1RF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_616_11 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RE1LA_1RB0RC_0RF0RG_1LA0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_1LE1RA_1LB0LC_0LF0LG_1RA0RA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_616_12 : ~halts (TM_from_str "1RB0LF_1RC1LA_1RD0RC_1RE1LG_0LA1LE_0LB1LC_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_616_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_1LG1LA_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_616_14 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0RC_0LE1RG_1LA---_0RC1LE_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_616_15 : ~halts (TM_from_str "1RB0LF_1RC1RC_0RD1LG_1RE0RC_0LA1LB_1LB1LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_616_16 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA0LD_1LE1LG_1RF---_0RB1LB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_616_17 : ~halts (TM_from_str "1RB0LG_0LC1LB_1LD1RC_1RE1LA_1RF1LE_0RC0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_616_18 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_0LE0RD_0RC1LF_1RE0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_616_19 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LD1LC_1RB1LF_1RB0RE_1LC0LA_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_616_20 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE1LD_1LC0LA_0RB0RD_1RB0RF_---1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_616_21 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD0RD_0LE---_0RG0LF_0LG1LF_1RA0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_616_22 : ~halts (TM_from_str "1RB0LG_1LC---_0RC0RD_1LF1LE_1RC0LE_1LA1LG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_616_23 : ~halts (TM_from_str "1RB0LG_1LC0LE_---1LD_1LA0RF_1RF1RA_1RD0RB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_---1RD_1RA0LF_1LF1LA_1LD0LB_0RA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_616_24 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_0LC0LA_0RF---_1RA0RA_0RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_0RC0RA_0LF---_1LA0LA_0LF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.
