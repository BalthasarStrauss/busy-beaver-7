(* BEC7_963.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 963) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_963_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LA0LD_1RE0LG_1RE0RF_0RE0RA_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F A [1] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_963_01 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RA_1LE0RG_1RB0LF_0LE1LD_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1LD1LA_1RE0LG_1LB0RF_0RE1RD_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_963_02 : ~halts (TM_from_str "1RB---_0LC0LB_1RD1LC_1LC1RE_1RA0RF_0RG1RF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LD1RC_1RC1LE_1LA0LF_0LG1LF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_963_03 : ~halts (TM_from_str "1RB---_0LC0LE_1LD1LB_1LA0LB_1RF1LE_0RG0RF_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_963_04 : ~halts (TM_from_str "1RB---_0LC0LF_0RC1RD_1LE0LG_1LA1LD_1RC0LF_1LE0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_963_05 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0LD_1RA1LB_1LF1LE_1RB0LE_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_963_06 : ~halts (TM_from_str "1RB---_0LC1RD_1RE1RD_1RE1RA_1LF0RC_1RB0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1LE1LD_1LE1LA_1RF0LC_1LB0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_963_07 : ~halts (TM_from_str "1RB---_0LC1RF_0RD0RC_1LE1RD_1LA0LF_0LG1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_963_08 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0RG_1LE0LA_1LF0LB_1RG1LF_1RC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_963_09 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RF_1RE0RG_0LF0RG_0RA1LB_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LF_1LE0LG_0RF0LG_0LA1RB_0RB0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_963_10 : ~halts (TM_from_str "1RB---_0RC1LC_1RD0RG_1LE1RD_0LF0LE_0RA0LD_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1LD0LG_1RE1LD_0RF0RE_0LA0RD_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_963_11 : ~halts (TM_from_str "1RB---_0RC1LD_1LC1LA_1RE0LD_0RE1RF_0RG0RF_1LG0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_963_12 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RG_0LE0LD_1LA1LF_1LE0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LG_0RE0RD_1RA1RF_1RE0LG_1LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_963_13 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RC_0LD0LE_1LA1LG_1RG0LC_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LC_0RD0RE_1RA1RG_1LG0RC_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_963_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_0LF0RE_0LG---_1RA0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_963_15 : ~halts (TM_from_str "1RB---_1LC0RB_1RD1LD_1LA0LE_1LE0LF_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_963_16 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1LG_1RF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_963_17 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_0RE0LD_0LB1RF_1RD0RG_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_0LE0RD_0RB1LF_1LD0LG_0LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_963_18 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1RE1LD_1RF0RE_0LG0RE_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_963_19 : ~halts (TM_from_str "1RB---_1LC1LG_1RE1LD_0LB0LD_0LG1RF_0RE0RF_0LA1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B F E [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_963_20 : ~halts (TM_from_str "1RB---_1LC1RA_0LC0LD_1RE0LE_0RF0RA_1LD0RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC0RD_1LE0RE_0LF0LA_1RD0LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_963_21 : ~halts (TM_from_str "1RB---_1LC1RA_0LC0LD_1RE0LE_1RF0RA_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC0RD_1LE0RE_1LF0LA_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_963_22 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RD1RE_0RF1LF_1RB0RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LD1LE_0LF1RF_1LB0LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_963_23 : ~halts (TM_from_str "1RB---_1LC1RA_1LD1RC_1RE0LD_0LF1RF_0LB0RG_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD1LC_1LE0RD_0RF1LF_0RB0LG_0LF0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_963_24 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1LE1RB_0RF1RG_1LD1RE_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1RE1LB_0LF1LG_1RD1LE_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
