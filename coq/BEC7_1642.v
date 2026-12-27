(* BEC7_1642.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1642) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_1642_00 : ~halts (TM_from_str "1RB---_0LB0LC_1LD1RG_1RE0RF_0RG1RF_0RD0LA_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1RD1LG_1LE0LF_0LG1LF_0LD0RA_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B C [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1642_01 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RA_1LE0RG_1RB0LF_0LE1LD_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1LD1LA_1RE0LG_1LB0RF_0RE1RD_1LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1642_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1RD_1RE0LG_0LF1LG_0RA0LE_1LE0RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat E B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1642_03 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1RD_1RC0LD_0LF1LB_1RA1LD_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LE1LD_1LC0RD_0RF1RB_1LA1RD_0LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1642_04 : ~halts (TM_from_str "1RB---_0LC1RA_0RA1RD_1LE0RD_0LE1LF_1RF1RG_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_0LA1LD_1RE0LD_0RE1RF_1LF1LG_0LB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1642_05 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LD_1LE0RD_0LF1LB_0RC0LC_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1642_06 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1LE0LC_0LF1LE_1RA1LG_0LF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1642_07 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1LC_1LE0LF_0LC1LA_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1642_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1RB0LE_1RG0LC_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1LB0RE_1LG0RC_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1642_09 : ~halts (TM_from_str "1RB---_0RC1RC_1RD1LC_1LE0LF_0LC1LA_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1642_10 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1RF_0LE0LB_1RE1LF_1RG0RF_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_0RD1LF_0RE0RB_1LE1RF_1LG0LF_0LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1642_11 : ~halts (TM_from_str "1RB---_1LC0LF_1LD0LB_1RE1LC_1RF0RE_0RA0LG_0LD1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1642_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RC0RF_0LG1RF_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LC0LF_0RG1LF_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1642_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1RE0LD_0LF1RE_0LB0RG_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_1LE0RD_0RF1LE_0RB0LG_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1642_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_1RC1RE_0LC---_0RB0LG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_1LC1LE_0RC---_0LB0RG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1642_15 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE1RF_0RF1RG_1LF0RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE1LF_0LF1LG_1RF0LG_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1642_16 : ~halts (TM_from_str "1RB---_1LC1RA_1LD0LC_0RE0LB_1LF0RE_1RG0RC_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD0RC_0LE0RB_1RF0LE_1LG0LC_0RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1642_17 : ~halts (TM_from_str "1RB---_1LC1RA_1LD0LC_1LE1LC_1RF0RG_0RC0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD0RC_1RE1RC_1LF0LG_0LC0LG_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1642_18 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1LF0RF_0RG1RF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1RF0LF_0LG1LF_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1642_19 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LE1RE_1LC0RF_1RA0RG_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RE1LE_1RC0LF_1LA0LG_1RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1642_20 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RF_1RG1RF_0RD0LB_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LF_1LG1LF_0LD0RB_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1642_21 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_0LE0RF_0RC1LD_0RG1RA_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_0RE0LF_0LC1RD_0LG1LA_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1642_22 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE0RG_0RD1RF_1RB0RA_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1LE0LG_0LD1LF_1LB0LA_1RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1642_23 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RC_1LE0LD_0RF0RG_1RB1RE_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LC_1RE0RD_0LF0LG_1LB1LE_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1642_24 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_0LB1LE_1LA1RF_0RC1RF_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
