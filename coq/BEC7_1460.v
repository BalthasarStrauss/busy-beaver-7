(* BEC7_1460.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1460) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1460_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_0LE0RF_1LF0LE_1LG1LD_1RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1460_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA1LE_0LC1LF_0LG0RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1460_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA1LE_0LG0LC_---1RA_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1460_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1RA1LE_0LC0LF_1LD---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1460_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1RG1LE_1RD0LF_1LD0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1460_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1LD0LE_1RF1LE_0RD0LA_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1460_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1RA1LE_0LF0LC_0LG0LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1460_07 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RE1RD_0RC1LF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LE1LD_0LC1RF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1460_08 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RF1RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LF1LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1460_09 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD0RF_0RE1RD_1LB---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD0LF_0LE1LD_1RB---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1460_10 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LC1RD_1RE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RC1LD_1LE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1460_11 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0RC_0LD0LA_1LE1RF_1RG1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0LC_0RD0RA_1RE1LF_1LG1LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1460_12 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD---_0LE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD---_0RE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1460_13 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RF_1RE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0LF_1LE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1460_14 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD1RF_0RE---_1LF1RE_0LA0LF_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD1LF_0LE---_1RF1LE_0RA0RF_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_1460_15 : ~halts (TM_from_str "1RB1LA_1RC1RC_0RD0RG_1RE0RF_1LF1RE_1LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_0LD0LG_1LE0LF_1RF1LE_1RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F A [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1460_16 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RE_1RF1RE_---1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1RD0LE_1LF1LE_---1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1460_17 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RG_0RE0LB_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LG_0LE0RB_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1460_18 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC1LA_0RG1RE_1LC0RF_0RE1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC1RA_0LG1LE_1RC0LF_0LE1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1460_19 : ~halts (TM_from_str "1RB1LB_0LC0RA_1LF1LD_1LE---_0RE0RA_0LG0RC_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1460_20 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LD---_1RE0RD_0LF1LE_1RG0LG_1RD0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1460_21 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RD1RA_0RE1RD_1RG0RF_1RE---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RB_0LD1LA_0LE1LD_1LG0LF_1LE---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1460_22 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD---_1RF0RE_0LB1RD_1LA0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD---_1LF0LE_0RB1LD_1RA0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1460_23 : ~halts (TM_from_str "1RB1LB_1RC1LB_1RD0RG_0RE---_1LF1RE_0LA0LF_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RB_1LD0LG_0LE---_1RF1LE_0RA0RF_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1460_24 : ~halts (TM_from_str "1RB1LB_1RC1RE_0RD1RG_1LA1RD_1LF0RE_0LF1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LE_0LD1LG_1RA1LD_1RF0LE_0RF1RB_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
