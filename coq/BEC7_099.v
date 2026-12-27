(* BEC7_099.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 99) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_099_00 : ~halts (TM_from_str "1RB0RD_1LC1LA_1LE1LA_---0LB_1RF1LD_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_099_01 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_099_02 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_099_03 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LE_1LF0RF_1LG0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_099_04 : ~halts (TM_from_str "1RB0RD_1RC1LG_0RD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RG_0LD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_099_05 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD0RF_1RG1LE_1RC0LE_1RA0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD0LF_1LG1RE_1LC0RE_1LA0LE_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_099_06 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LA1RC_1LE1RD_1LA0LE_0RC0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_0RA1LC_1RE1LD_1RA0RE_0LC0LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_099_07 : ~halts (TM_from_str "1RB0RD_1RC1RF_0RD0RC_1LD0LE_1LB1LF_1RA1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_099_08 : ~halts (TM_from_str "1RB0RE_0LC0LB_1LD1LB_1LE---_1RF1LE_1RG0RF_0LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_099_09 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LC_1RA0LF_0RA1LA_1LD1LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_099_10 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RG0RF_---1RE_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_---1LE_0RG1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_099_11 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LC1LD_1RD1RB_1LF0RE_0LF1LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RC1RD_1LD1LB_1RF0LE_0RF1RG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_099_12 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LC1LD_1RA0LG_1RA1LF_0LE1LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_099_13 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RE1LD_0LC0LF_0RA0LF_0LG0LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_099_14 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD0LB_0RG0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD0RB_0LG0LB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_099_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD1RF_1RG0LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD1LF_1LG0RA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_099_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA1RF_1RD0RG_1LA1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA1LF_1LD0LG_1RA1RC_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_099_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RE0LG_1RA1RF_0RA---_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LE0RG_1LA1LF_0LA---_1RD1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_099_18 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RA---_0LG0RE_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_099_19 : ~halts (TM_from_str "1RB0RE_1RC0RC_0LD0RB_1RB1LE_1LG1LF_0LA1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_099_20 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LC0RD_1LA1RD_1LF1RE_0LA0LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RC0LD_1RA1LD_1RF1LE_0RA0RF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_099_21 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LD0RG_1LA1RB_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_1RD0LG_1RA1LB_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_099_22 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD1RC_1LA0LD_0RA0LF_0LG1RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LE_1RD1LC_1RA0RD_0LA0RF_0RG1LA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_099_23 : ~halts (TM_from_str "1RB0RF_0LC1LB_1LE1LD_0LB---_1LF0LG_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_099_24 : ~halts (TM_from_str "1RB0RF_0LC1RD_1RE1LA_0RE---_1LC1RE_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LD_1LE1RA_0LE---_1RC1LE_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.
