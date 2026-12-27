(* BEC7_1831.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1831) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=001 *)
Lemma bec7_1831_00 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD---_1LE1LD_1LF0RG_1RA0LD_0RA1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D G F [1] [1] [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1831_01 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0RD_1RE1RC_0RF0LE_1LG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LG0LD_1LE1LC_0LF0RE_1RG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1831_02 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RD1RC_1LE1RD_0LF0LE_1RA1LF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_0LD1LC_1RE1LD_0RF0RE_1LA1RF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1831_03 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1LE_---1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1RE_---1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1831_04 : ~halts (TM_from_str "1RB0RC_1LB1LC_0LD1RG_0LE1LD_1RF1LE_0RA0RF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1831_05 : ~halts (TM_from_str "1RB0RC_1LC---_1LD1RA_1LE1RG_1LF1RE_0RD0LF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1RD1LA_1RE1LG_1RF1LE_0LD0RF_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1831_06 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RE1RD_1LB1RD_0RF0LA_0RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RB_1LE1LD_1RB1LD_0LF0RA_0LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1831_07 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RD1RC_1LE0RG_0LE0LF_1RA1RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LD1LC_1RE0LG_0RE0RF_1LA1LD_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1831_08 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LC0LC_1LD1RF_1RA0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RC0RC_1RD1LF_1LA0LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1831_09 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LF0LD_1RE---_0RE0RF_1RG0LF_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RF0RD_1LE---_0LE0LF_1LG0RF_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1831_10 : ~halts (TM_from_str "1RB0RC_1LC1RB_0LD0LC_0RE0LB_0RF---_1LG1RE_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_0RD0RC_0LE0RB_0LF---_1RG1LE_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1831_11 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LD0RA_1LB1RE_0LB0LF_---0LG_1LB1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat D A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1831_12 : ~halts (TM_from_str "1RB0RD_0LB1LC_1LD---_0RE1RG_1RF1RA_1LB0RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1RD---_0LE1LG_1LF1LA_1RB0LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1831_13 : ~halts (TM_from_str "1RB0RD_0LC1RA_1RA1LB_0RE---_0RF1LF_1LG0RF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LA_1LA1RB_0LE---_0LF1RF_1RG0LF_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1831_14 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LC1RA_0LB0LE_1LF---_0LG1LE_0RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1831_15 : ~halts (TM_from_str "1RB0RD_0RC1LE_1LD1RF_1LE0RD_0LE0LA_1LA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RE_1RD1LF_1RE0LD_0RE0RA_1RA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1831_16 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RE_1RB0LE_---0LG_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LE_1LB0RE_---0RG_1LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1831_17 : ~halts (TM_from_str "1RB0RD_1LC---_1RA1LD_1LE1RD_1RC0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1LA1RD_1RE1LD_1LC0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1831_18 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RD_0LG1RE_0RF1RC_0RB---_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LD_0RG1LE_0LF1LC_0LB---_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1831_19 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1RD_1RE0LD_0RB1RE_---1RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD1LD_1LE0RD_0LB1LE_---1LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1831_20 : ~halts (TM_from_str "1RB0RD_1RC---_0RD0RA_1RE0RF_1LF1RE_0LG0LF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_0LD0LA_1LE0LF_1RF1LE_0RG0RF_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1831_21 : ~halts (TM_from_str "1RB0RD_1RC1LA_0RD1RF_1LE1RD_0LA0LE_---0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RA_0LD1LF_1RE1LD_0RA0RE_---0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1831_22 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LD_1LA0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=0001 *)
Lemma bec7_1831_23 : ~halts (TM_from_str "1RB0RD_1RC1LD_0LA0RC_1LE0RF_1LF---_1LB0LG_0LB0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C [1] [0] [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1831_24 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD1LF_0RG1LE_1RB0LE_1LE0RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD1RF_0LG1RE_1LB0RE_1RE0LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
