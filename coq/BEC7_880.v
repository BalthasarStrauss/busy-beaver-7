(* BEC7_880.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 880) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_880_00 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LF1LD_1RE1LC_---0LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_880_01 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_1RF1LE_1RG0RD_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_1LF1RE_1LG0LD_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_880_02 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD---_1LE1RG_1LF0LE_0RA1LE_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RD_1RD---_1RE1LG_1RF0RE_0LA1RE_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_880_03 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA1LD_1LE0LF_1LC1LG_---0LE_0LE0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_880_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE0LD_0LC1LB_1RC1RF_1RG---_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE0RD_0RC1RB_1LC1LF_1LG---_1LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_880_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_0LC1LB_1RF1RE_1RG1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE0RD_0RC1RB_1LF1LE_1LG1RB_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_880_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1RF0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1LF0LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_880_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF0RB_0RG0LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF0LB_0LG0RE_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_880_08 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LF1RG_---1RA_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RF1LG_---1LA_1RF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_880_09 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RF1LD_1RB0LD_0RA0LC_1RG---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LF1RD_1LB0RD_0LA0RC_1LG---_1RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=001 *)
Lemma bec7_880_10 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD0RA_1LB0LE_0LG0LF_0LD1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LB_1RD0LA_1RB0RE_0RG0RF_0RD1RC_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F C [1] [1] [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_880_11 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0LD_1RE1LC_1RA0RE_1RB1LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_880_12 : ~halts (TM_from_str "1RB1RC_0LA1RG_1LD0LC_0RD1RE_0RG1RF_1LC1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LG_1RD0RC_0LD1LE_0LG1LF_1RC1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_880_13 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD1RC_0RE0LD_0LC1RF_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1RG_1RD1LC_0LE0RD_0RC1LF_0LG---_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_880_14 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RG_---1RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LG_---1LG_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_880_15 : ~halts (TM_from_str "1RB1RC_0RC1RG_1RD1RA_1LE0RB_---1LF_1RD0LF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_1LD1LA_1RE0LB_---1RF_1LD0RF_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_880_16 : ~halts (TM_from_str "1RB1RC_1LA---_1RA0RD_1LE1RD_0RF0LC_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1LA0LD_1RE1LD_0LF0RC_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_880_17 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RA1LD_1RA1RE_1LF0RE_0LF0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_0LA1RD_1LA1LE_1RF0LE_0RF0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_880_18 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RF0LD_1LE1RF_0RA0LE_1RD0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_1LF0RD_1RE1LF_0LA0RE_1LD0LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_880_19 : ~halts (TM_from_str "1RB1RD_0LC0LB_1RA1LC_1LE0RF_0RG1RF_---1RE_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RB_1LA1RC_1RE0LF_0LG1LF_---1LE_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_880_20 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RF_0RE1RD_1LF1RA_1LG0LF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0LD1LF_0LE1LD_1RF1LA_1RG0RF_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_880_21 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0LG_1RE1LC_1RF0RE_1LF0LA_1LD1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_880_22 : ~halts (TM_from_str "1RB1RD_0RC1LF_1RD0RB_0LE0RD_0LA1LF_1LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_880_23 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA1LC_1RF1LE_1LD0LD_1RG0RF_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_880_24 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_0LD1RE_1LF0LE_1RB0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.
