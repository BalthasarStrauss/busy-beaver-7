(* BEC7_1797.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1797) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1797_00 : ~halts (TM_from_str "1RB1RE_0LC0LB_---1LD_1RA1LC_1LF0RF_0RG1RF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RB_---1RD_1LA1RC_1RF0LF_0LG1LF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1797_01 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RE1LD_1RB0LD_1RA1RF_0RG---_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LC_1LE1RD_1LB0RD_1LA1LF_0LG---_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1797_02 : ~halts (TM_from_str "1RB1RE_0LC1LF_1LD1LC_1RA0LB_1LD0RE_1LC0LG_---1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1797_03 : ~halts (TM_from_str "1RB1RE_0LC1RG_1LE1LD_1LC---_0RA1LF_1LA0LF_0RG1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1797_04 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RE_0RD1RC_1LF0RA_1LG1RF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LE_0LD1LC_1RF0LA_1RG1LF_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1797_05 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LA0RD_1RC---_0RA1RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RC_1RA0LD_1LC---_0LA1LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1797_06 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LD1RA_1LA0LD_0RG1RF_1LD1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RB_1RD1LA_1RA0RD_0LG1LF_1RD1LC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1797_07 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RG_1RC---_1LF0RE_0LF0LA_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LG_1LC---_1RF0LE_0RF0RA_1RA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1797_08 : ~halts (TM_from_str "1RB1RE_1LC0LB_0LE0LD_1LB0LG_1RF0LE_0RF0RA_0RD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1797_09 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF1LE_---1RG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF1RE_---1LG_0RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1797_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LC1LD_1RA1LD_0RG1RB_0RB1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0RC1RD_1LA1RD_0LG1LB_0LB1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1797_11 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD1RC_1LA0RC_0LB1LF_---0LG_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_1LD1LC_1RA0LC_0RB1RF_---0RG_0RF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1797_12 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA0LC_0RF---_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA0RC_0LF---_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1797_13 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA0RE_0RF0LA_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA0LE_0LF0RA_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1797_14 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RB_0RF1LE_---1RG_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LB_0LF1RE_---1LG_0RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1797_15 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC1LA_0RF1RB_1LC0RE_0RG1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC1RA_0LF1LB_1RC0LE_0LG1LB_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1797_16 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LC1LD_1RA1RE_0RG1LF_1LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_0RC1RD_1LA1LE_0LG1RF_1RC0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1797_17 : ~halts (TM_from_str "1RB1RE_1RC---_0LC0LD_1RA1LD_1LF0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_0RC0RD_1LA1RD_1RF0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1797_18 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RC_0LA1LD_0LF0LF_1LA1LG_1LE1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1797_19 : ~halts (TM_from_str "1RB1RE_1RC0LD_0RD0RG_1LA1RD_1LF0RE_0LF0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RD_0LD0LG_1RA1LD_1RF0LE_0RF0RA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1797_20 : ~halts (TM_from_str "1RB1RE_1RC1LB_0RD0RC_1RE1RC_0LF1LE_1LA1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1797_21 : ~halts (TM_from_str "1RB1RE_1RC1LF_0RD0LA_1LB0RC_0LB---_0LB1LG_0LB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1797_22 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD0RC_0LA1LD_0LB0RB_1LG1LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1797_23 : ~halts (TM_from_str "1RB1RE_1RC1LG_1LD0RC_1RE1LD_1RA0LF_1RG1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1797_24 : ~halts (TM_from_str "1RB1RE_1RC1RF_1RD---_0LD1LA_1LD0RE_0RG0LA_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1LD---_0RD1RA_1RD0LE_0LG0RA_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
