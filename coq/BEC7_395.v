(* BEC7_395.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 395) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_395_00 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RF0LD_0LE1LD_1RC---_1RD0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_395_01 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LE1LG_1RA1LC_0LC0RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_395_02 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LF_1LG1RE_0LC---_1LD1LC_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_395_03 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0LE_1RA1LC_1LC0LA_0RG0LG_---0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_395_04 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LG1LD_1LE---_1RE1LF_1LC0LB_1RB1LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_395_05 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD1LD_1RE0LC_0RF1LD_1RG---_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD1RD_1LE0RC_0LF1RD_1LG---_0LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_395_06 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RE1LC_1RG1RF_1RD0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0LE1RC_1LG1LF_1LD0LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=10 d1=11 *)
Lemma bec7_395_07 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0LF_0LE1LD_1RA0LD_1RC0LG_---0RF") c0.
Proof. solve_bec7_vm 1000%N 0%nat D B B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_395_08 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0LC_0RE1LC_1RF0RA_1RG1RE_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD0RC_0LE1RC_1LF0LA_1LG1LE_0RD1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F C C [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_395_09 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD---_1RE0LD_0RF1RE_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD---_1LE0RD_0LF1LE_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_395_10 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RB1LD_1LE---_0LF0LE_1LA1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_395_11 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1RG_0LE1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1LG_0RE1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_395_12 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RF1LD_0LE1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_395_13 : ~halts (TM_from_str "1RB0RC_1LC1LF_0RA1RD_1RA0LE_1LD1LE_1RB1LG_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_395_14 : ~halts (TM_from_str "1RB0RC_1RC0RC_1LD0RA_0LE1LA_1RF1LF_0LG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_395_15 : ~halts (TM_from_str "1RB0RC_1RC1LB_1RD0RC_1LE1LB_0LA0LF_1LG0RG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_395_16 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RG_0RF0LE_0LA1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LG_0LF0RE_0RA1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1000 *)
Lemma bec7_395_17 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LF1RA_0RE0RC_1LB1RG_0RC0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RF1LA_0LE0LC_1RB1LG_0LC0RB_---0LC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat D C (@nil Sym) (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_395_18 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_395_19 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RF0RD_1LE1RD_1LA0LE_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_0LF0LD_1RE1LD_1RA0RE_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_395_20 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LD0LC_0LE0RF_1RF---_0RA0LB_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_1RD0RC_0RE0LF_1LF---_0LA0RB_1LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_395_21 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LD0LC_1LE0RE_1RF1RB_---0RA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_1RD0RC_1RE0LE_1LF1LB_---0LA_1LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_395_22 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LG_1RF0LE_1LA0LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_395_23 : ~halts (TM_from_str "1RB0RD_1RC1LE_0RD0RC_1LD0LE_1LB1LF_1RA0LG_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_395_24 : ~halts (TM_from_str "1RB0RD_1RC1RD_1RD0LE_1LC0RA_1LF0LE_1RA0LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_1LD0RE_1RC0LA_1RF0RE_1LA0RG_---1LD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B E (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;1] [0;0;1] 5000%N. Qed.
