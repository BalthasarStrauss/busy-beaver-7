(* BEC7_1785.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1785) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1785_00 : ~halts (TM_from_str "1RB0RF_1RC1LB_0RD0RE_1LA---_1RD1RE_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RB_0LD0LE_1RA---_1LD1LE_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1785_01 : ~halts (TM_from_str "1RB0RF_1RC1RE_0RD---_0LE0RC_0LF0RE_0RA0LG_1LA1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1785_02 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RD1LB_1LE1LD_1RF0LE_0LD1RG_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1785_03 : ~halts (TM_from_str "1RB0RG_0LC1LC_0RA1RD_1LE1RD_0RF0LE_0LD1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RC_0LA1LD_1RE1LD_0LF0RE_0RD1LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1785_04 : ~halts (TM_from_str "1RB0RG_0LC1RD_0LD1LC_1RA0LE_1LD0LF_---0RA_0RA1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1785_05 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD1RF_0RE1RD_1LF0RA_1LB1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_0RD1LF_0LE1LD_1RF0LA_1RB1RD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1785_06 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RA_1LE1RB_1LF1RE_0RD0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LA_1RE1LB_1RF1LE_0LD0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1785_07 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD1RA_1LE0LF_0RC0LD_1LD0LC_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1785_08 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1LF_1LE0RE_1RB0LE_1LB---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD1RF_1RE0LE_1LB0RE_1RB---_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1785_09 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RF_1LE---_1RB0LE_1RB1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LF_1RE---_1LB0RE_1LB1LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1785_10 : ~halts (TM_from_str "1RB0RG_0RC1RC_0LD1RG_1LD0LE_0LF1LD_1RG1LE_0RA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0010 *)
Lemma bec7_1785_11 : ~halts (TM_from_str "1RB0RG_0RC1RG_0LD---_1LE0LE_1LF0LD_1RA0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_0RD---_1RE0RE_1RF0RD_1LA0LG_1LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1785_12 : ~halts (TM_from_str "1RB0RG_1LC0LA_0RC1RD_0RA1LE_1LF1RE_1LC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0LC1LD_0LA1RE_1RF1LE_1RC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1785_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RC_1LE0LD_1RB0LD_1RA0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LC_1RE0RD_1LB0RD_1LA0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1785_14 : ~halts (TM_from_str "1RB0RG_1LC1LE_1LD1RC_0RB0LD_1LA0RF_---1RE_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RE_1RD1LC_0LB0RD_1RA0LF_---1LE_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1785_15 : ~halts (TM_from_str "1RB0RG_1LC1LE_1LD1RC_0RE0LD_0LC1RF_0RA0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RE_1RD1LC_0LE0RD_0RC1LF_0LA0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1785_16 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RD0LC_0RE1RD_1LB1RF_1RA0RB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1LD0RC_0LE1LD_1RB1LF_1LA0LB_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1785_17 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB1RE_1RA1RF_0RA0RD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB1LE_1LA1LF_0LA0LD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1785_18 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB1RE_1RA1RF_0RA1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB1LE_1LA1LF_0LA1RD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1785_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE0LD_1RA0LC_0RF1RE_1LA1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE0RD_1LA0RC_0LF1LE_1RA1LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_1785_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LB1RD_1RC1LE_---0LF_1LD0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RB1LD_1LC1RE_---0RF_1RD0RF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F D [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_1785_21 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LD_1LE0LC_1RF1LD_---1LB_0RF0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat D G B [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1785_22 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE1LD_1RF0RB_0RA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE1RD_1LF0LB_0LA0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1785_23 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0RF_1RF0LD_0RA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0LF_1LF0RD_0LA1RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1785_24 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0RF0LE_1RG---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0LF0RE_1LG---_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
