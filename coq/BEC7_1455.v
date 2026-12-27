(* BEC7_1455.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1455) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1455_00 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LC_0LA0LE_1LF0RG_1LC1RF_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0RC_0RA0RE_1RF0LG_1RC1LF_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1455_01 : ~halts (TM_from_str "1RB0RE_1RC0RE_1RD0RG_0LA---_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_1LD0LG_0RA---_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=01 *)
Lemma bec7_1455_02 : ~halts (TM_from_str "1RB0RE_1RC1RC_1RD0RF_1LA---_0RA1LD_0LG0LF_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F A C [0;0] [1;1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1455_03 : ~halts (TM_from_str "1RB0RE_1RC1RD_1RD0RB_1LA0RG_1LF1RE_0LA0LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_1LD0LB_1RA0LG_1RF1LE_0RA0RF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1455_04 : ~halts (TM_from_str "1RB0RF_0RC---_0RD1RC_1LE1RE_1LF1RG_1RC0LF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0LD1LC_1RE1LE_1RF1LG_1LC0RF_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1455_05 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0LA_1LE1RC_1RF1RA_1LG1RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD0RA_1RE1LC_1LF1LA_1RG1LE_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1455_06 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD0RE_1LB1RD_1RA1LE_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD0LE_1RB1LD_1LA1RE_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1455_07 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD---_1RE0RG_1LF0RA_1RB1LB_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD---_1LE0LG_1RF0LA_1LB1RB_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1455_08 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE---_0RF0LG_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE---_0LF0RG_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1455_09 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RD_1LE1RA_1RB0LE_1RE0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1LD_1RE1LA_1LB0RE_1LE0LE_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1455_10 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE0RD_1RB0LE_1LG0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE0LD_1LB0RE_1RG0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1455_11 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE1LD_1RB0LE_0RG---_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE1RD_1LB0RE_0LG---_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1455_12 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD1RB_0LE1LG_0RF0LD_0RB0LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD1LB_0RE1RG_0LF0RD_0LB0RE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1455_13 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1LD1RE_---1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1RD1LE_---1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1455_14 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RE_1LE---_0LE1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LE_1RE---_0RE1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1455_15 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0RC_0LD0LE_1RA1LA_1RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD0LC_0RD0RE_1LA1RA_1LG0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1455_16 : ~halts (TM_from_str "1RB0RF_1LB1RC_1RE0RD_1LA1RD_1LA---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1LC_1LE0LD_1RA1LD_1RA---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1455_17 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RD0LC_1LB1RE_1LF1RE_---1RG_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_0LD0RC_1RB1LE_1RF1LE_---1LG_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1455_18 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE0LD_0LC0LG_1LF1RF_1RA0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LE0RD_0RC0RG_1RF1LF_1LA0LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1455_19 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE1LD_1LC0LD_0RG1RA_1RE0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LE1RD_1RC0RD_0LG1LA_1LE0RE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1455_20 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC1LD_1RE0LD_0RG1RA_1LG---_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC1RD_1LE0RD_0LG1LA_1RG---_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1455_21 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LD1LC_1RA1LE_1LG0LA_1RC0LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1455_22 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LD0LC_0RE0LC_0RA1RE_1RA---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_1RD0RC_0LE0RC_0LA1LE_1LA---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1455_23 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LD1LC_1RE0LC_1LB0RF_0RA1RD_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1455_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LE1LA_1LC0RG_0RC0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RE1RA_1RC0LG_0LC0LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
