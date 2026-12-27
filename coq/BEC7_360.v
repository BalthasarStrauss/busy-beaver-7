(* BEC7_360.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 360) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_360_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1LE0RB_1LF1LE_1RD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_360_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE0LB_1LC0LE_1RA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_360_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1LE_0RB1LE_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_360_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RC1LD_0LC0LE_0LF0RB_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_360_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_0LC0RF_1RD1RB_---1LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_360_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1LG_1LB1RF_1RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1RG_1RB1LF_1LC0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_360_06 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RE0LD_0RB1LE_1RF1LD_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_360_07 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RD1LB_1LF1LE_1LF0LD_1RA1LE_---0RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_360_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LE0LD_0LE0LF_1RF0RF_1LB0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_360_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_0LE0LC_0RC0RG_1RG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LF0RD_0RE0RC_0LC0LG_1LG---_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D E [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_360_10 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LD1LD_0LE0LG_1LF0RC_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_360_11 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE1LD_1RC0LB_1RA1LG_0LD0RA_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_360_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1LD_0LE---_1LB0RG_1RA1LF_0LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_360_13 : ~halts (TM_from_str "1RB0RA_1RC1LE_0RD0RA_1RE---_1LF0RF_1LB0LG_0LF1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_360_14 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_1RA1LE_1LD0LF_1LD0LC_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_360_15 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD1LG_0LF0LE_---1LC_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_360_16 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD1LE_0LC0RA_1LC0LF_0RD0LD_1RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_360_17 : ~halts (TM_from_str "1RB0RB_0LC0RA_1RE1LD_1LC0LF_---1RB_0LG1RD_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_360_18 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LA1LE_1LD1RF_0RE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RA1RE_1RD1LF_0LE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_360_19 : ~halts (TM_from_str "1RB0RB_1RC0RD_0LB---_1LE1RB_1LF1RA_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LD_0RB---_1RE1LB_1RF1LA_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_360_20 : ~halts (TM_from_str "1RB0RC_0LA---_0RD1RC_1LE1RD_0LF0LE_1RG1LF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_360_21 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD0RF_1LE1RD_1RB0LE_---1RG_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD0LF_1RE1LD_1LB0RE_---1LG_1LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_360_22 : ~halts (TM_from_str "1RB0RC_1LC---_0RG1RD_1LE0RD_0LE1LF_0RF0LB_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LG1LD_1RE0LD_0RE1RF_0LF0RB_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_360_23 : ~halts (TM_from_str "1RB0RC_1LC---_1LD1RC_1RG1RE_1LF0RE_0LF0LD_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1RD1LC_1LG1LE_1RF0LE_0RF0RD_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_360_24 : ~halts (TM_from_str "1RB0RC_1LC0LD_0LE1LD_0LB0RG_0LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
