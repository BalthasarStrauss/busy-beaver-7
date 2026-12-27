(* BEC7_1317.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1317) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1317_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1LB0RF_1RG1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1RB0LF_1LG1LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1317_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD---_0RG0LA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD---_0LG0RA_1RF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1317_02 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA1RF_1RD0RE_1LA0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA1LF_1LD0LE_1RA0LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1317_03 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RG_1RE0LB_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD0LG_1LE0RB_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1317_04 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RC_1LE1RA_1LF1RD_0RD0LG_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD1LC_1RE1LA_1RF1LD_0LD0RG_1RC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1317_05 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RG_1LA1RD_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LG_1RA1LD_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1317_06 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RG_1LA1RD_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LG_1RA1LD_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1317_07 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LC0LD_1RA1LD_1RF1RE_1LC0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_0RC0RD_1LA1RD_1LF1LE_1RC0LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1317_08 : ~halts (TM_from_str "1RB0RE_1RC1RE_0LC0LD_1RA1LD_1RF1RB_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LE_0RC0RD_1LA1RD_1LF1LB_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1317_09 : ~halts (TM_from_str "1RB0RF_0LC---_0LC0LD_1RE1LD_1LF1RA_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RC0RD_1LE1RD_1RF1LA_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1317_10 : ~halts (TM_from_str "1RB0RF_0LC---_1LE1LD_1LE1LG_1RA0LC_0RA1RE_1LC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1317_11 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE0LG_0LA---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE0RG_0RA---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1317_12 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE1LD_1RB0LE_1RG0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE1RD_1LB0RE_1LG0LC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1317_13 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_0LD1RE_1LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_0RD1LE_1RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1317_14 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_0RE---_1LE0RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_0LE---_1RE0LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1317_15 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD1RC_1RB0RF_1RC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD1LC_1LB0LF_1LC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1317_16 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1RC_0LE0LD_0RF0LC_0RG---_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1LC_0RE0RD_0LF0RC_0LG---_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_1317_17 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0LC0LG_1RF1LA_1RA0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_0RC0RG_1LF1RA_1LA0LB_1RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A D G [1] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1317_18 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD1RC_0RE0LD_0LB1RA_0RA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD1LC_0LE0RD_0RB1LA_0LA0LC_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1317_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0LA_1LB1LE_1RA0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0RA_1RB1RE_1LA0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1317_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE1LF_1LC1LE_1RG0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE1RF_1RC1RE_1LG0LB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1317_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RE0LD_0LC1RB_1LD1RG_---0RE_0RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LE0RD_0RC1LB_1RD1LG_---0LE_0LE1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1317_22 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1LE_1RA1RG_1RE0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1RE_1LA1LG_1LE0LA_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1317_23 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_1RG0RA_0LE1RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_0RE1LA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1317_24 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE1RF_1RA0LA_1RG0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE1LF_1LA0RA_1LG0RE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
