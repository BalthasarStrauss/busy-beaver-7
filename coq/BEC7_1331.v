(* BEC7_1331.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1331) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1331_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1LC_0RE1RD_0RG1RF_0RA1RG_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD1RC_0LE1LD_0LG1LF_0LA1LG_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1331_01 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RD_1RF1RA_1RG0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LD_1LF1LA_1LG0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1331_02 : ~halts (TM_from_str "1RB---_0LC0RD_1LE1RD_1RC0RG_0RG0LF_0RB0LE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RE1LD_1LC0LG_0LG0RF_0LB0RE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1331_03 : ~halts (TM_from_str "1RB---_0LC1LD_0LA0LD_1RE1LE_1RF1LE_1RG0RF_0LG1LB") c0.
Proof. solve_bec7_vm 1000%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1331_04 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_1LG1LE_1RF0LE_0RF0RD_0LC0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1331_05 : ~halts (TM_from_str "1RB---_0LC1RE_0LE1LD_1LE0RG_0RF0LC_1RA0LF_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_0RE1RD_1RE0LG_0LF0RC_1LA0RF_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1331_06 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LE_1LE0RF_0RD0LC_1RG0LG_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RE_1RE0LF_0LD0RC_1LG0RG_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1331_07 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_0LE0LD_1RA0RF_0LB1RC_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_0RE0RD_1LA0LF_0RB1LC_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1331_08 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1LC_1LE1LF_0LC1LA_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1331_09 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RB_0LE1LG_0LD0LF_1RF1RC_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LB_0RE1RG_0RD0RF_1LF1LC_1RA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1331_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RE_0LF0LE_0RA1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LE_0RF0RE_0LA1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1331_11 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RC_0LD1LE_1RB0RF_1RG0LC_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LC_0RD1RE_1LB0LF_1LG0RC_0RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1331_12 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RG_0LE0LD_1RA1LC_0RC0RA_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LG_0RE0RD_1LA1RC_0LC0LA_1LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1331_13 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RD_1LE0RF_0LF0LE_0RA1RA_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LD_1RE0LF_0RF0RE_0LA1LA_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1331_14 : ~halts (TM_from_str "1RB---_1LB1LC_1LA1RD_1RE0LD_0RE1RF_1LG0RF_0LB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1331_15 : ~halts (TM_from_str "1RB---_1LC0LA_0RE0LD_1RE0LG_0LF0RC_1RD0LB_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C E [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1331_16 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB0RG_1RF0LE_0RF0RA_1RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1331_17 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB1LG_1RF0LE_0RF0RA_0RG0RE") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1331_18 : ~halts (TM_from_str "1RB---_1LC0LD_0RD1LB_1RE1LD_0LA1LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1331_19 : ~halts (TM_from_str "1RB---_1LC0RA_0LD1LC_1RE0LC_0RF1RB_1LD0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RD1RC_1LE0RC_0LF1LB_1RD0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1331_20 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1RD_0RB1LE_1LF1RE_0LC0LF_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1LD_0LB1RE_1RF1LE_0RC0RF_1LD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1331_21 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_0LE0LF_1RF0RG_1RE0RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_0RE0RF_1LF0LG_1LE0LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1331_22 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_1LF0LF_1RG0RA_1RB1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1331_23 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LB1LG_1RF1RB_1LG1RF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RA1RD_1RB1RG_1LF1LB_1RG1LF_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1331_24 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LB_0RB1RF_0LC0RF_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RB_0LB1LF_0RC0LF_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
