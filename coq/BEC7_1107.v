(* BEC7_1107.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1107) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1107_00 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD1RC_0RE0RG_1LF0RE_0LF0LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LC_1LD1LC_0LE0LG_1RF0LE_0RF0RA_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1107_01 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD---_1RE1RD_0RF0RG_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD---_1LE1LD_0LF0LG_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1107_02 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD0RD_---1LE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RD0LD_---1RE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1107_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD---_0LD1RE_1RF1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD---_0RD1LE_1LF1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1107_04 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0LF_0LE0LD_1RE0RB_0RG1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0RF_0RE0RD_1LE0LB_0LG1LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1107_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RG_1LE0LE_1RF1LD_---0RG_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1107_06 : ~halts (TM_from_str "1RB1LA_1RC1RG_1LD---_1RE1RD_1LF0RE_0LF0LA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_1RD---_1LE1LD_1RF0LE_0RF0RA_1RD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1107_07 : ~halts (TM_from_str "1RB1LB_0LC1RF_---1RD_1LE0RG_0LE1LA_1RC1LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LF_---1LD_1RE0LG_0RE1RA_1LC1RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1107_08 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RE0LD_1LC1LG_1LA0RF_0RE1RC_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=01 d1=1 *)
Lemma bec7_1107_09 : ~halts (TM_from_str "1RB1LB_1RC0LE_0RD0RC_1LE0RG_1RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_0LD0LC_1RE0LG_1LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G A [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1107_10 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD---_1RF0RE_0LB1RD_1LA0RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD---_1LF0LE_0RB1LD_1RA0LG_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1107_11 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LA0RC_0LE1LE_1LF0LG_0LA1LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1107_12 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD1RC_1RA1RE_1LF0RE_0LF1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD1LC_1LA1LE_1RF0LE_0RF1RG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1107_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LC_0RF1RE_1RF0RG_1RB1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RC_0LF1LE_1LF0LG_1LB1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1107_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LE_0RB0RD_0LG1LF_---1LE_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1107_15 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LE_1RA---_1LF1LE_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1107_16 : ~halts (TM_from_str "1RB1LC_1LA1RB_0RD0RE_---1LB_1RF1RC_1LG1RF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0LD0LE_---1RB_1LF1LC_1RG1LF_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1107_17 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_1RE1RC_1LF---_1LG0RF_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_1LE1LC_1RF---_1RG0LF_0RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1107_18 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RE0LD_0LC0RA_0RF0LA_1RG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LE0RD_0RC0LA_0LF0RA_1LG---_1RE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1107_19 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_1LA0LG_1RF0RB_0LD1RB_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1107_20 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LC_1LA0LE_0RB0LF_1RD1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1107_21 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LE0LD_0LC0LC_1LA1LG_0RB0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_1107_22 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0RE0RF_---1RG_0LC1LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1107_23 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD0RB_0LE1LA_1LG1LF_1RD---_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1107_24 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LA1LC_0LF0RE_---0LC_1RG0LD_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
