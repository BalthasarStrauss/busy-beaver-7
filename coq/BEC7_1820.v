(* BEC7_1820.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1820) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1820_00 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1RC_1LE0LD_0RA1RG_1RA0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD1LC_1RE0RD_0LA1LG_1LA0LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1820_01 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD0RE_0LA---_1RF1RE_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RB_1LD0LE_0RA---_1LF1LE_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1820_02 : ~halts (TM_from_str "1RB1RE_1RC1LE_1RD0RC_0LA1LD_0LF1LG_---1LA_0LE1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1820_03 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD0RB_0RB0LE_0LD1LC_1RC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD0LB_0LB0RE_0RD1RC_1LC1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1820_04 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RD1LC_---1RE_1LF0RA_0RG1RA_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RB_1LD1RC_---1LE_1RF0LA_0LG1LA_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1820_05 : ~halts (TM_from_str "1RB1RF_0LC0RB_0RE1LD_1LC0LD_0RG1RF_1RA0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_0LE1RD_1RC0RD_0LG1LF_1LA0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1820_06 : ~halts (TM_from_str "1RB1RF_0LC1LE_1RD0LB_1RE1RF_1LC0RD_1RE1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RE_1LD0RB_1LE1LF_1RC0LD_1LE1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1820_07 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LD1LB_0LE1RB_1RF0LE_0RF0RA_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1820_08 : ~halts (TM_from_str "1RB1RF_0LC1RC_1LE1LD_1RB0LD_0RG0RA_1RA1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LC_1RE1RD_1LB0RD_0LG0LA_1LA1LE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1820_09 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_0RF0LC_1RG0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_0LF0RC_1LG0LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1820_10 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_1RD0RF_1RG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_1LD0LF_1LG0LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1820_11 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD0RB_0LD1LE_1RA1LG_1RA1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD0LB_0RD1RE_1LA1RG_1LA1LC_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1820_12 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE0RG_1RB0LE_0LC0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE0LG_1LB0RE_0RC0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1820_13 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD1RA_1LE0LA_1RB0LE_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RD1LA_1RE0RA_1LB0RE_0RC0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1820_14 : ~halts (TM_from_str "1RB1RF_1LC---_1RA0RD_1LE1RD_1LC0LE_0RG1LG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LA0LD_1RE1LD_1RC0RE_0LG1RG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1820_15 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC0LD_1LE1RG_1LF1LD_0RD0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC0RD_1RE1LG_1RF1RD_0LD0LA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1820_16 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RB0LD_1RE0LC_1LA1RG_0RE0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1LB0RD_1LE0RC_1RA1LG_0LE0LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1820_17 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RE0LD_1LC0LC_1LF0RE_1LG0RC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1LE0RD_1RC0RC_1RF0LE_1RG0LC_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1820_18 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LD0LC_1LE---_0RF0RG_1RA1RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RD0RC_1RE---_0LF0LG_1LA1LG_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1820_19 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RE_1RE0LD_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0LD0LE_1LE0RD_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1820_20 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0LC_1RA1LE_---0LD_1RA0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD0RC_1LA1RE_---0RD_1LA0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1820_21 : ~halts (TM_from_str "1RB1RF_1RC1LB_0RD0RG_1LE---_0LE0LA_1LE0RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RB_0LD0LG_1RE---_0RE0RA_1RE0LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1820_22 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD0LG_1RF1LE_1LD0LE_1RA0RF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1820_23 : ~halts (TM_from_str "1RB1RF_1RC1RE_0RD---_1LA1RD_0LA---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_0LD---_1RA1LD_0RA---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1820_24 : ~halts (TM_from_str "1RB1RG_0LB1LC_1LD0LE_1LE---_1RE0RF_1LA1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1RC_1RD0RE_1RE---_1LE0LF_1RA1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
