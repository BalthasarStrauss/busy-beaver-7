(* BEC7_421.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 421) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_421_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_1LF0LE_1LG0LG_1RD0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_421_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LA_0LE0LG_1LF1LA_0LE0LD_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_421_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LB_0LE0LG_1LF1LD_1RA0LD_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_421_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE0LE_1LF0LG_1RA1LD_---0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_421_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RC_1LD0RE_1LB0LF_1LG---_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_421_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1LA_1RE---_1LF0LC_0LG0RG_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_421_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RG_0LE0LC_1LF0LE_1LA1LD_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_421_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LF1RE_0RC1LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_421_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LB_1LE0RE_0LF0LD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_421_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1RA1LE_0LF0LC_0LG0LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_421_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_1LG1RC_1LF0LA_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_421_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG0LE_0RG0LF_1RA---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_421_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RE_1LA1LE_0LF1RC_1LC1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_421_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LF_0LE1RE_1RB1LC_0LG1LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_421_14 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD0RG_0RE1RD_1LF1RE_0LA0LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD0LG_0LE1LD_1RF1LE_0RA0RF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_421_15 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD---_1LD0LE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD---_1RD0RE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_421_16 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD---_1LD1RE_1LF0RE_0LF0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD---_1RD1LE_1RF0LE_0RF0RA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_421_17 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD1RG_1LE---_1LF0RE_0LF1RG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD1LG_1RE---_1RF0LE_0RF1LG_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_421_18 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1LE0RC_1RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD0LG_1RE0LC_1LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_421_19 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD---_1RE1RD_1LF0RE_0LF0LA_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD---_1LE1LD_1RF0LE_0RF0RA_1LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_421_20 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0RG_1RE1RD_1LA0RA_0RE0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD0LG_1LE1LD_1RA0LA_0LE0RB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_421_21 : ~halts (TM_from_str "1RB1LB_1LA1LC_1RE0LD_0LC---_1RB1RF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_421_22 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_0RA0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_421_23 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LE0LD_0LE---_1LA0LB_1LC0RG_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat B G G (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_421_24 : ~halts (TM_from_str "1RB1LB_1RC1LF_0RD0RC_1RE1RG_1LF1RE_0LA0LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RF_0LD0LC_1LE1LG_1RF1LE_0RA0RF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
