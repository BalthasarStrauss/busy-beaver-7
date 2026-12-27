(* BEC7_1566.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1566) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1566_00 : ~halts (TM_from_str "1RB0RB_0LC1RA_1LD1RC_0RE0LD_1LC1RF_1RG0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LA_1RD1LC_0LE0RD_1RC1LF_1LG0LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1566_01 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LE0LD_0RA0LF_0RG0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RE0RD_0LA0RF_0LG0RA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1566_02 : ~halts (TM_from_str "1RB0RB_1LA0RC_1RD0RG_1LE1RD_1LF0LE_0RA0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA0LC_1LD0LG_1RE1LD_1RF0RE_0LA0RE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=0 d1=001 *)
Lemma bec7_1566_03 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RC0LD_0LE1RF_0LC1LD_0RA0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1LC0RD_0RE1LF_0RC1RD_0LA0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F E C [0] [0] [0;0;1] [0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1566_04 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LA1LE_1LD1RF_1RG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RA1RE_1RD1LF_1LG0LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1566_05 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RG1RD_1LF0RE_0RD---_0LF0LC_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LG1LD_1RF0LE_0LD---_0RF0RC_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1566_06 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RD0LC_0RE---_1LB1RF_1RD0RA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_1LD0RC_0LE---_1RB1LF_1LD0LA_1LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1566_07 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD0RC_0LD0LE_---1RF_0LG1RA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD0LC_0RD0RE_---1LF_0RG1LA_1LE1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1566_08 : ~halts (TM_from_str "1RB0RC_0LA1RF_0LD1RG_1LE0LE_1LA0LD_0RF0RA_---1RB") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1566_09 : ~halts (TM_from_str "1RB0RC_1LC---_1RD1RC_1LE0RC_0RG0LF_0LE1LD_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD1LC_1RE0LC_0LG0RF_0RE1RD_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1566_10 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LE0LD_0LB0LD_1LF---_1RG1LE_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1566_11 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LB0LD_1RA0RF_0LC0RG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RB0RD_1LA0LF_0RC0LG_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1566_12 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LB0LD_1RA0RF_1RA0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RB0RD_1LA0LF_1LA0LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1566_13 : ~halts (TM_from_str "1RB0RC_1RC0RB_0LD1RC_1LG1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1566_14 : ~halts (TM_from_str "1RB0RC_1RC1LB_0LD0RC_0RB1LE_0LF1RA_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1566_15 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_---1LC_1LB1RG_0RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1566_16 : ~halts (TM_from_str "1RB0RD_0LB0LC_1LD1LF_0RE1RG_1RA1RD_0RD---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0RC_1RD1RF_0LE1LG_1LA1LD_0LD---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1566_17 : ~halts (TM_from_str "1RB0RD_0RC0RF_1RD---_1LE1RD_1LA0LE_1RG1RC_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LF_1LD---_1RE1LD_1RA0RE_1LG1LC_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1566_18 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE1LF_1RB0LE_0RG1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE1RF_1LB0RE_0LG1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1566_19 : ~halts (TM_from_str "1RB0RD_1LC0LA_0LC1RA_0LE0LD_1RF1LD_0RG---_0RB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat D G B [0] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1566_20 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA1LB_1RG0RE_1RF0RF_1LB1RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1LA1RB_1LG0LE_1LF0LF_1RB1LE_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1566_21 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA1LB_1RC0RE_---0RD_1RA0LG_1RB1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1566_22 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA1LB_0LE0RA_1LE0LF_1LB0LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_1566_23 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RD0LC_1LE1RG_0RF0RE_1LA0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0LD0RC_1RE1LG_0LF0LE_1RA0RB_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1566_24 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RC_0RA0LE_0LD1LF_1LE0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B [1] [0] [1;0] [1;1] 5000%N. Qed.
