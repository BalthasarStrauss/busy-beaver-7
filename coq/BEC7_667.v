(* BEC7_667.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 667) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_667_00 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RA1LC_1RE1RD_1LF0RE_0LF0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1LA1RC_1LE1LD_1RF0LE_0RF0RC_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_667_01 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LD---_1LE1RG_0RF0LE_0LC1RA_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LD_1RD---_1RE1LG_0LF0RE_0RC1LA_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_667_02 : ~halts (TM_from_str "1RB0RD_0RC1RF_1RD---_1LE1RD_1LA0LE_0RG0LA_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1LD---_1RE1LD_1RA0RE_0LG0RA_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_667_03 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LC1RA_1LE0LD_1RF1LD_0RB0RF_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_667_04 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1RG_1LE0RC_1RA0LF_0LE1LD_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1LD1LG_1RE0LC_1LA0RF_0RE1RD_1LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_667_05 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0LE_1LC0RA_1LF0LE_1RA1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1LD0RE_1RC0LA_1RF0RE_1LA1RC_---0RA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [0;1;1;1] [0;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_667_06 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0LC_1LE0RD_0RG1RF_1LC1RF_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD0RC_1RE0LD_0LG1LF_1RC1LF_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_667_07 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_1RD1LA_1LF1RE_0LG0LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LC_1LD1RA_1RF1LE_0RG0RF_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_667_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_1RE0LG_0RF---_0RB1LF_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_1LE0RG_0LF---_0LB1RF_1RC1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_667_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1LB0RF_0RG1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1RB0LF_0LG1LE_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_667_10 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RA0RF_1RG1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LA0LF_1LG1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_667_11 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LE0RF_0LB1RF_1RA0LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RE0LF_0RB1LF_1LA0RG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_667_12 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LC1LA_0RF1LA_1LC0RE_1RG---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LD_0RC1RA_0LF1RA_1RC0LE_1LG---_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=01 *)
Lemma bec7_667_13 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD---_1LD0RA_1RF1RE_1LB0RE_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD---_1RD0LA_1LF1LE_1RB0LE_0RB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_667_14 : ~halts (TM_from_str "1RB0RE_1RC0RE_0RD1RD_1LB1RG_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_0LD1LD_1RB1LG_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_667_15 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD1LE_1RG0LC_1LF1LD_0LA---_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_667_16 : ~halts (TM_from_str "1RB0RE_1RC1RC_1RD0RG_1LA0LB_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LC_1LD0LG_1RA0RB_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_667_17 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD0LA_1LA0RG_1LF0RE_0LF1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_0LD0RA_1RA0LG_1RF0LE_0RF1LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_667_18 : ~halts (TM_from_str "1RB0RF_0LB1RC_0RD0LC_1LE1RA_1LC1RE_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1LC_0LD0RC_1RE1LA_1RC1LE_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_667_19 : ~halts (TM_from_str "1RB0RF_0LC0LB_1RE0RD_1LB1RD_1RA1RF_1LC1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RB_1LE0LD_1RB1LD_1LA1LF_1RC1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_667_20 : ~halts (TM_from_str "1RB0RF_0LC1LE_1LE1LD_0LB---_1LF1LB_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_667_21 : ~halts (TM_from_str "1RB0RF_0LC1LE_1LE1LD_0LB---_1RF1LB_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_667_22 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0LB_1LE1LG_1RA0LD_0RA1RE_0RC1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_667_23 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD---_0LE0LD_1RA1LE_0RG1RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD---_0RE0RD_1LA1RE_0LG1LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_667_24 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LD1RA_1LE1RD_0RC0LE_1RG0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RD1LA_1RE1LD_0LC0RE_1LG0LB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
