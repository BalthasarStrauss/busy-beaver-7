(* BEC7_1542.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1542) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1542_00 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RE0RA_0RC---_1RF0LA_1LG1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1LE0LA_0LC---_1LF0RA_1RG1LE_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1542_01 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA1LC_---0RE_1RF1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_1LA1RC_---0LE_1LF1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1542_02 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LB---_1LE0RG_0LE1LF_1RB1LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_1RB---_1RE0LG_0RE1RF_1LB1RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1542_03 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1LF_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1RF_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1542_04 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LF_0LE1LA_1RC1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1542_05 : ~halts (TM_from_str "1RB1RE_1LC0RB_0RA1LD_1RA1LF_0LD1LE_1LG1LE_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1542_06 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD1LC_1LE0LE_1RF1LD_1RG0RF_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1542_07 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LC1LD_1RA1LG_0RA1LF_1LC0RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_0RC1RD_1LA1RG_0LA1RF_1RC0LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1542_08 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA0RE_0RF1LC_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA0LE_0LF1RC_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1542_09 : ~halts (TM_from_str "1RB1RE_1LC1RG_0RA0LD_1LB0LC_1LG1RF_0RB---_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_0LA0RD_1RB0RC_1RG1LF_0LB---_1LB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1542_10 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RA1LD_1LC0LD_1RF1RA_0RG---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1LA1RD_1RC0RD_1LF1LA_0LG---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1542_11 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1LC_1RE0LC_0RF1RA_1LD0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_0RD1RC_1LE0RC_0LF1LA_1RD0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1542_12 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RG_1LA1RD_1LF0RE_0LF0LA_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LG_1RA1LD_1RF0LE_0RF0RA_0LD1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1542_13 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LD---_0RE0RB_1LF0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_1RD---_0LE0LB_1RF0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1542_14 : ~halts (TM_from_str "1RB1RE_1RC1RD_1RD0RB_1LA0RG_1LF0RE_0LF0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_1LD0LB_1RA0LG_1RF0LE_0RF0RA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1542_15 : ~halts (TM_from_str "1RB1RE_1RC1RE_0RD0RG_0RE---_1LF0RD_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_0LD0LG_0LE---_1RF0LD_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1542_16 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1LB_1LA1RD_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD1RB_1RA1LD_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1542_17 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1RE0LE_0LA---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1LE0RE_0RA---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1542_18 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0LD1RE_1LC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0RD1LE_1RC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1542_19 : ~halts (TM_from_str "1RB1RF_1LC0RB_1RD0LC_0RE1RD_1LB1RA_0LB0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_1LD0RC_0LE1LD_1RB1LA_0RB0LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1542_20 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LA1RD_---0RE_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LC_1RA1LD_---0LE_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1542_21 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0LE_0LF1LC_1LF0LD_1RG1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1542_22 : ~halts (TM_from_str "1RB1RF_1RC0LD_0RD1RA_1LE1RD_0LE0LA_0RG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_0LD1LA_1RE1LD_0RE0RA_0LG---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1542_23 : ~halts (TM_from_str "1RB1RF_1RC0RE_1RD1RB_1LE---_0RF1RE_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LE_1LD1LB_1RE---_0LF1LE_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1542_24 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LC1LD_1LB1LE_1RF---_0RG0RA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_0RC1RD_1RB1RE_1LF---_0LG0LA_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
