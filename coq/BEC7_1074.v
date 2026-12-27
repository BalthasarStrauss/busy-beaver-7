(* BEC7_1074.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1074) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1074_00 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RC_1LE1RC_0LA1LE_0LB1LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1074_01 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0LC_1RE0RG_0RF0RA_1LD1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0RC_1LE0LG_0LF0LA_1RD1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1074_02 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RD_1LE0RE_1RF0LE_0RC1RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LD_1RE0LE_1LF0RE_0LC1LG_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1074_03 : ~halts (TM_from_str "1RB1LC_0LA0LB_0RD0RG_1RF1RE_0RC---_1LB1RF_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0LD0LG_1LF1LE_0LC---_1RB1LF_0LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1074_04 : ~halts (TM_from_str "1RB1LC_0LA1LF_0LD---_1LE0LD_1LA0RA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1074_05 : ~halts (TM_from_str "1RB1LC_0LA1LF_0LD0RE_0LE---_1RA1LD_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=11 *)
Lemma bec7_1074_06 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD1LG_1LA0LD_0RE1RF_0LF0RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1074_07 : ~halts (TM_from_str "1RB1LC_0LC1RD_---1LA_1LE0RE_0RF1RE_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_---1RA_1RE0LE_0LF1LE_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1074_08 : ~halts (TM_from_str "1RB1LC_0LC1RD_0LC1LA_1RE0RF_0LF---_0RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_0RC1RA_1LE0LF_0RF---_0LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1074_09 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LB_1RE0RD_0LF1LE_1RG0LG_1RD0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1074_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LC_0RF1RE_1RF0RG_1RB1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RC_0LF1LE_1LF0LG_1LB1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1074_11 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD---_1LA0LG_1RF1LE_1RD0RF_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1074_12 : ~halts (TM_from_str "1RB1LC_1LA1RB_0RC0LD_0LE1LG_1RF1LE_0RB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1074_13 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LG_0LE---_1RF0LE_0RF1RB_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1074_14 : ~halts (TM_from_str "1RB1LC_1LC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1074_15 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1110 *)
Lemma bec7_1074_16 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RE_1RE1LE_0RA0LF_0LD0LG_0LD---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D E (@nil Sym) (@nil Sym) [0;1;1;0] [1;1;1;0] [0;0;0;1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1074_17 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RA_1RG1RE_1LF1RE_0LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0LA_1LG1LE_1RF1LE_0RD0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1074_18 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RE_1LA0RF_---1LA_0RG1RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA0LE_1RA0LF_---1RA_0LG1LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1074_19 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RG1RD_1LA0LE_0LD1LF_0LC---_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1074_20 : ~halts (TM_from_str "1RB1LD_1LC1RA_1RF0RA_0LE0RF_1LB0LE_---0RG_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_1LF0LA_0RE0LF_1RB0RE_---0LG_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1074_21 : ~halts (TM_from_str "1RB1LD_1LC1RD_1RG1LA_---0RE_1LF1RE_0RG0LF_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LD_1LG1RA_---0LE_1RF1LE_0LG0RF_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=011 *)
Lemma bec7_1074_22 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RB0LD_1LE0LC_1LA1LA_0RG0RF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat D F G [0] [0] [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1074_23 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RC_0RF0LE_1LB1RD_1RC1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1074_24 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RE_0LG1RC_1LF1RG_0RA0LF_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0RA0LE_0RG1LC_1RF1LG_0LA0RF_1LE1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
