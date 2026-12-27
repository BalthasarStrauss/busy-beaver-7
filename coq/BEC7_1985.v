(* BEC7_1985.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1985) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1985_00 : ~halts (TM_from_str "1RB0LD_1LC---_1RD0LC_0RE1RA_1RE0RF_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LD0RC_0LE1LA_1LE0LF_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1985_01 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LD1LC_1RA1LE_1LF0RD_1LC0LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1985_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0LD_1LA1LG_0RB1RA_1LD---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1985_03 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RD0LC_0LB1RE_1RF---_1LG0RC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LD0RC_0RB1LE_1LF---_1RG0LC_---0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1985_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_0LG1LC_1RF1RE_1RC1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_0RG1RC_1LF1LE_1LC1LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1985_05 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LD1LB_1RA---_1RF1LE_0RA0RF_0LC0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=0001 *)
Lemma bec7_1985_06 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LE1LA_0RB0RA_1LF0RG_0LA0LD_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E D B [0] [0] [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1985_07 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB0LG_1LA1LE_0RB1RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1985_08 : ~halts (TM_from_str "1RB0LE_0LC1LD_1RA0LB_1LC0RG_1RD1RF_1RG---_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RD_1LA0RB_1RC0LG_1LD1LF_1LG---_1LD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1985_09 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_0LF0RE_0LG---_1RA0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1985_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1LA_0RB1RA_0LF---_1RB0LG_1LF1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1985_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1LD_1RA1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1985_12 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LG1LA_1LA0RD_0LF1LC_1LC---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1985_13 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1RF_0RB1RA_1LA1LE_---1LG_1RB1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1985_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1LB_1LE---_1LA1LF_0LA1LD_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1985_15 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD---_1LE1RA_1RF1LD_0LG0RF_1RE1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1985_16 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1RE_1LA1LF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1985_17 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RF_1LA0RC_0LF1LD_0LB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LF_1RA0LC_0RF1RD_0RB0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1985_18 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1LB_0LE1RB_1RA---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1985_19 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RF1LD_1RC1LE_1LC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_1985_20 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD1RA_0LE0RB_1LB1LC_1RB0RG_1LD---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D B (@nil Sym) (@nil Sym) [1;1;0] [0;1;0] [0;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1985_21 : ~halts (TM_from_str "1RB0LF_1LB1LC_0LD0RC_1RE1LA_1RC1LE_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1985_22 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RD1RC_1LE0RC_1RB0LF_0LA1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_1LD1LC_1RE0LC_1LB0RF_0RA1RD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1985_23 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RE_1RE0RC_1LA0RD_0LA0LG_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LE_1LE0LC_1RA0LD_0RA0RG_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1985_24 : ~halts (TM_from_str "1RB0LF_1RC1LA_1RD0RC_1RE---_0LA1LE_0LB1LG_0LD1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
