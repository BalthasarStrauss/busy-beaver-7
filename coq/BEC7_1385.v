(* BEC7_1385.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1385) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1385_00 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD---_1RE1RD_1LF0RE_0LF0LA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD---_1LE1LD_1RF0LE_0RF0RA_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1385_01 : ~halts (TM_from_str "1RB1LG_1RC1LB_1RD0RC_0RE0LE_0LF0RB_1LA---_0LD1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1385_02 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_1RF1LE_0LA1RG_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_1LF1RE_0RA1LG_0LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1385_03 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RC_0LE0LD_1LG0RF_0RC1RE_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD1LC_0RE0RD_1RG0LF_0LC1LE_1LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1385_04 : ~halts (TM_from_str "1RB1RA_0RC0LC_0LD0RE_1LE1LC_0RA1LF_1LD0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=001 *)
Lemma bec7_1385_05 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LD0RA_0LE1LE_1RC0LF_0LG1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LE_1RD0LA_0RE1RE_1LC0RF_0RG1RC_0RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A F C [1] [1] [0;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1385_06 : ~halts (TM_from_str "1RB1RA_1LC0LF_1RF1LD_0LE0LG_0RC0LB_---0RA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_1LF1RD_0RE0RG_0LC0RB_---0LA_1RC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1385_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF1LG_1RG0RB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF1RG_1LG0LB_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1385_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_0LE1LB_1LB0LD_1LB1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_0RE1RB_1RB0RD_1RB1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1385_09 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RD1RF_1RG0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LD1LF_1LG0LA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1385_10 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG1LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1385_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_---0RF_0RG1RF_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_---0LF_0LG1LF_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1385_12 : ~halts (TM_from_str "1RB1RA_1RC1LA_1RD---_1LE0RG_1RA0LF_0LE1LD_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1LD---_1RE0LG_1LA0RF_0RE1RD_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1385_13 : ~halts (TM_from_str "1RB1RB_1LC1RE_1LD1RC_0RB0LD_0LC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_1RD1LC_0LB0RD_0RC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1385_14 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RA_1LE1RG_1LF1RE_0RD0LF_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD0LA_1RE1LG_1RF1LE_0LD0RF_0RF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1385_15 : ~halts (TM_from_str "1RB1RC_0LB0LC_0RD1LF_1RE---_1LC1RD_1RA1RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RB0RC_0LD1RF_1LE---_1RC1LD_1LA1LG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1385_16 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD0RE_1LE1LG_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1385_17 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF0RG_1LD1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF0LG_1RD1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1385_18 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LB0LD_---0RA_1RB1LG_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_1LE0RD_1RB0RD_---0LA_1LB1RG_0LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1385_19 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RF0LD_1LE1RF_0RA0LE_1RD0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_1LF0RD_1RE1LF_0LA0RE_1LD0LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=101 *)
Lemma bec7_1385_20 : ~halts (TM_from_str "1RB1RD_0LB1RC_0RD1RA_1LE0RG_0RA0LF_1LG---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1LC_0LD1LA_1RE0LG_0LA0RF_1RG---_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C G G [1;1] [0;0] [1;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1385_21 : ~halts (TM_from_str "1RB1RD_0LC0RB_1RA1LD_1RA0LE_1LG0LF_---1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1385_22 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0LG_1LE0RA_1LF1RE_0RG0LF_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0LD0RG_1RE0LA_1RF1LE_0LG0RF_0RC1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1385_23 : ~halts (TM_from_str "1RB1RD_0RC---_1LB0RD_1LE0RA_1LF1RE_0RG0LF_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RB0LD_1RE0LA_1RF1LE_0LG0RF_1RE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1385_24 : ~halts (TM_from_str "1RB1RD_1LC---_0RD1RC_1LE0RA_1LF1RE_1LG0LF_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0LD1LC_1RE0LA_1RF1LE_1RG0RF_0LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
