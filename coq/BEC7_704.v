(* BEC7_704.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 704) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_704_00 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LB_1LA0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_704_01 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_1LF0LG_0RE0RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_704_02 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LD_0LF0LG_1LA0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_704_03 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1RE_1LF0LA_1LB0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_704_04 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE1LF_1LF1LA_0LA1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_704_05 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD---_1LD1RA_0LA1LF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD---_1RD1LA_0RA1RF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_704_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LF_1LA0RC_0LA1LD_0RG1RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1RF_1RA0LC_0RA1RD_0LG1LA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_704_07 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1LC_1RB1LA_1RB0RE_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_704_08 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE1RD_1RE---_1LA0RC_0LA1LE_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_1LE1LD_1LE---_1RA0LC_0RA1RE_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_704_09 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1LE---_0LA0LD_0LG1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_704_10 : ~halts (TM_from_str "1RB0LF_0RC0RB_1RD---_0LE0LF_0LA1LD_0LG1RF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_704_11 : ~halts (TM_from_str "1RB0LF_1LC0LA_0LB1LD_0LE1LD_1RF---_1RG1LA_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_704_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_---1LD_0LE1LD_1LF1LG_1LA0RD_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G A [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_704_13 : ~halts (TM_from_str "1RB0LF_1LC0RG_---1RD_0LE1LD_1LF0LF_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_704_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD1RC_---1LE_0RB0LA_1LA1LF_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_704_15 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE1RD_1LG1RE_1LA0RC_0LA0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE1LD_1RG1LE_1RA0LC_0RA0LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_704_16 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LD1RC_1RE1RD_1LA0RD_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_0RD1LC_1LE1LD_1RA0LD_0RA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_704_17 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LA0RD_1RC1RE_1RC---_0LA1LC_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_1RA0LD_1LC1LE_1LC---_0RA1RC_1RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_704_18 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LG0RA_1LA---_0RD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_704_19 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LA0LA_1LG1LA_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_704_20 : ~halts (TM_from_str "1RB0LF_1RC1LE_0LD0RC_1RB1LB_0LA1LB_---1LG_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=01 d1=1 *)
Lemma bec7_704_21 : ~halts (TM_from_str "1RB0LG_0LC0LG_0LD1RC_1LE1LB_1LF---_0RA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F A [0;1] [0;1] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_704_22 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RD1LC_1RE0RD_0LB0RD_0LA1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_704_23 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RF_1RE1RC_0LF0RC_0RD1LA_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1LF_1LE1LC_0RF0LC_0LD1RA_1RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_704_24 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LC_1RE0RD_1LF0RE_0LB0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
