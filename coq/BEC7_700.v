(* BEC7_700.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 700) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_700_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1RG_0RE0RF_1LC1RE_1RA0LG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1LG_0LE0LF_1RC1LE_1LA0RG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_700_01 : ~halts (TM_from_str "1RB---_0LB0RC_1RD0RC_1LE0LF_0LG1LF_0LD0RA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C B [0;1] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_700_02 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB0RF_1LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_700_03 : ~halts (TM_from_str "1RB---_0LC0RB_1RF1LD_0LE0RC_1LA1RG_1RB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=00 d1=1 *)
Lemma bec7_700_04 : ~halts (TM_from_str "1RB---_0LC1RA_0LC1RD_0LE0RF_1LA1LD_0RG1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_0RC1LD_0RE0LF_1RA1RD_0LG1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=11 *)
Lemma bec7_700_05 : ~halts (TM_from_str "1RB---_0LC1RG_1LB1RD_1LE1LF_1RE0LD_1LA1LD_0RB0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_700_06 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_1LB---_0RF1RE_0LB0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LE_1RB---_0LF1LE_0RB0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_700_07 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RA_1RE0RB_1LF1RE_0LG0LF_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LA_1LE0LB_1RF1LE_0RG0RF_1RB1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_700_08 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LG_1RE0RA_1LF1RE_0LB0LF_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RG_1LE0LA_1RF1LE_0RB0RF_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_700_09 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LF_0LE0LG_1RC1LE_1RB1LF_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_700_10 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RA_1LE0LC_1LF1LC_1RG1LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_700_11 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RE_1LE1RD_0LF0LE_0RA0LG_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1LD0LE_1RE1LD_0RF0RE_0LA0RG_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_700_12 : ~halts (TM_from_str "1RB---_1LC0LB_0RC1RD_0RF1RE_1LB1RE_0RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LC1LD_0LF1LE_1RB1LE_0LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_700_13 : ~halts (TM_from_str "1RB---_1LC0LB_0RE1RD_1LB1RD_0RF1RE_0RG0LA_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LE1LD_1RB1LD_0LF1LE_0LG0RA_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_700_14 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1RC_1LE0LD_0RE1RF_0RA0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1LC_1RE0RD_0LE1LF_0LA0RF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_700_15 : ~halts (TM_from_str "1RB---_1LC0RA_0LE1RD_0RG1RE_1LF1RE_0RC0LF_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RE1LD_0LG1LE_1RF1LE_0LC0RF_0RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_700_16 : ~halts (TM_from_str "1RB---_1LC0RA_0RE1RD_1LE1RD_1LF0LE_0RG0LE_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LE1LD_1RE1LD_1RF0RE_0LG0RE_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_700_17 : ~halts (TM_from_str "1RB---_1LC0RA_0RF1RD_0RB1LE_1LF1RE_1LG0LF_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LF1LD_0LB1RE_1RF1LE_1RG0RF_0LC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_700_18 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RF0RG_1RA1RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LF0LG_1LA1LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_700_19 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RE0LF_1RB1RC_1LG0LG_1RE0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_700_20 : ~halts (TM_from_str "1RB---_1LC0RD_0RD1LB_1LE1RD_0RA0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LD1RB_1RE1LD_0LA0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_700_21 : ~halts (TM_from_str "1RB---_1LC0RE_1LG1LD_1RB1RF_0LG1RA_1RC0RF_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RG1RD_1LB1LF_0RG1LA_1LC0LF_0LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_700_22 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_1LE1RD_0RF0LE_1LD0LG_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LF1RD_1RE1LD_0LF0RE_1RD0RG_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_700_23 : ~halts (TM_from_str "1RB---_1LC1LD_1RE1LA_1LB0LD_1RF1LE_0RG0RF_0LA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_700_24 : ~halts (TM_from_str "1RB---_1LC1LF_1LD1RC_0RE0LD_0LC1RF_0RG1RG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RD1LC_0LE0RD_0RC1LF_0LG1LG_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
