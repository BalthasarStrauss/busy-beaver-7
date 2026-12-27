(* BEC7_1620.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1620) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1620_00 : ~halts (TM_from_str "1RB---_0LC0LA_1LC1LD_1RE0LD_0RE1RF_1LG0RF_1LB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1620_01 : ~halts (TM_from_str "1RB---_0LC1RA_1RA1LD_0LC0RE_1LE0RF_1LG1RF_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1LA1RD_0RC0LE_1RE0LF_1RG1LF_1LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1620_02 : ~halts (TM_from_str "1RB---_0RC0LE_0LC1RD_1LB1RA_1LF0RG_1LB1LC_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0RC1LD_1RB1LA_1RF0LG_1RB1RC_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1620_03 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RC_0LE0LD_1RA0RC_---1RG_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LC_0RE0RD_1LA0LC_---1LG_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1620_04 : ~halts (TM_from_str "1RB---_0RC1RA_0LD1RC_1RE1RF_0RF0LB_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_0RD1LC_1LE1LF_0LF0RB_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1620_05 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0RA_1RE1LB_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1LD0LA_1LE1RB_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1620_06 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RB_0LD0LE_1RF0LG_1LF1RB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LB_0RD0RE_1LF0RG_1RF1LB_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1620_07 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RD_0RE1LD_1LF1RE_0LG0LF_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LD_0LE1RD_1RF1LE_0RG0RF_1LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1620_08 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RB_1LE1RC_1LF0LE_0RG0LE_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LB_1RE1LC_1RF0RE_0LG0RE_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1620_09 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LC_0RD1RE_1LF0RE_1RG1LG_0LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1620_10 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LC_0RE1RD_0LA0RF_0RA1RG_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1LD0RC_0LE1LD_0RA0LF_0LA1LG_1RB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1620_11 : ~halts (TM_from_str "1RB---_1LC0LC_0RD1RC_1LE0RG_0RF0LE_1LA1LD_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LD1LC_1RE0LG_0LF0RE_1RA1RD_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1620_12 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0LB_1RE1LD_0RF0RE_1LA1LD_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1620_13 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0LD_0LB0RF_1RD1LC_1RE0RF_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1620_14 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0RE0LD_0LC1RF_0RG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0LE0RD_0RC1LF_0LG---_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1620_15 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_1LE0LD_0RE1RF_0RG0LC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_1RE0RD_0LE1LF_0LG0RC_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1620_16 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_1LE0LD_0RF0RD_0RG1RF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_1RE0RD_0LF0LD_0LG1LF_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1620_17 : ~halts (TM_from_str "1RB---_1LC0RA_1RG1LD_1RE1LF_1LF1RE_0RC0LF_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LG1RD_1LE1RF_1RF1LE_0LC0RF_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1620_18 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_0RE1LF_0RG1RD_0RC1LA_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_0LE1RF_0LG1LD_0LC1RA_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1620_19 : ~halts (TM_from_str "1RB---_1LC0RD_0RD1RC_1LE0RG_0RF0LE_1LA1LD_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LD1LC_1RE0LG_0LF0RE_1RA1RD_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1620_20 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LB_0LE1RG_1RF1LD_0RB1LA_1LF1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1620_21 : ~halts (TM_from_str "1RB---_1LC0RF_1LF1LD_0RE0LA_1RB0LB_0RG0LE_0LB1RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1620_22 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0RC_1LE0RC_0RG0LF_0LE1RA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LD0LC_1RE0LC_0LG0RF_0RE1LA_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1620_23 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC1RF_1LB0RD_1RE---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC1LF_1RB0LD_1LE---_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1620_24 : ~halts (TM_from_str "1RB---_1LC1LB_0LD1LA_1RE0LD_0RE0RF_1LG1RF_0RC0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
