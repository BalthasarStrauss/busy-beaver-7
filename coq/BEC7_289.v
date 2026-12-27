(* BEC7_289.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 289) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=01 d1=11 *)
Lemma bec7_289_00 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LD0LC_1RD1RE_0RE1LF_0RG1LA_---1RB") c0.
Proof. solve_bec7_vm 1000%N 4%nat C E B [0;1] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_289_01 : ~halts (TM_from_str "1RB0LA_1LC1LB_1RD0LB_1LA0RE_0RD1RF_1RD0RG_0LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_289_02 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LF1LA_1RD1RE_---0RF_0RG0RB_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_1RF1RA_1LD1LE_---0LF_0LG0LB_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_289_03 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LD1RC_0RB0LD_1RC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1RD1LC_0LB0RD_1LC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_289_04 : ~halts (TM_from_str "1RB0LA_1RC1LE_1RD0RC_0LB0RG_1RA1RF_0LA1LF_---1RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_289_05 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LE1LD_1RB---_1RF0LE_0RF0RG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_289_06 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RE1RA_1RC1LB_0LC1RF_0LD0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_289_07 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD0RC_0LE0RD_1LF---_1RG0LB_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_289_08 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LG1LD_1LA0RF_0LC1RA_1RD1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_0RG1RD_1RA0LF_0RC1LA_1LD1LF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_289_09 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1LC_1RE0RD_1LE1LF_0LG1RA_0RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_289_10 : ~halts (TM_from_str "1RB0LC_0RC1RF_0LD1LE_1LE---_1RG1LA_1LA0RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1111 *)
Lemma bec7_289_11 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LC_---1LE_1RF1RB_1RA0RG_0RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RC_---1RE_1LF1LB_1LA0LG_0LF1LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_289_12 : ~halts (TM_from_str "1RB0LC_1RC0LC_0LA1LD_1LB0RE_1RD1RF_1RD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RC_0RA1RD_1RB0LE_1LD1LF_1LD1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_289_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LA1LD_1LA0RF_1LE1RA_1RD1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_0RA1RD_1RA0LF_1RE1LA_1LD1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_289_14 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RD0LD_1RE1LG_0LF0RE_0RB1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_289_15 : ~halts (TM_from_str "1RB0LD_0LC1RC_1LA0RC_0LF1LE_1RF1LG_1LA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_289_16 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LA0LD_1LA1LD_0RB1RF_1RB0RG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_289_17 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_1LE1LG_1RF0LE_0RF0RA_---0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_289_18 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LA0RA_0RA1LE_0LF---_0LG0LB_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_289_19 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD---_1LA1LE_1LA1LF_1LD1LC_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_289_20 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LF1LC_1RC1LF_---1RG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RF1RC_1LC1RF_---1LG_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_289_21 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_1RC1LF_1RB1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_1LC1RF_1LB1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_289_22 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_0LA1LE_1LA0RB_1RE1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LB_0RA1RE_1RA0LB_1LE1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_289_23 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RB_1RE---_1LF1RE_1LG0LF_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LB_1LE---_1RF1LE_1RG0RF_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_289_24 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RG_0LB0RD_1LC0LF_1LE---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
