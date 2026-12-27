(* BEC7_403.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 403) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_403_00 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD1RC_1LE0RB_1LB0LD_0LG1RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=010 *)
Lemma bec7_403_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LC0LD_1LA0LE_0RE1LF_1LD1RG_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_403_02 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA1RG_1LE0RD_0LE1LF_1RF1RB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA1LG_1RE0LD_0RE1RF_1LF1LB_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_403_03 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD1RC_1LC0LE_---0LA_1LA0LF_1RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_403_04 : ~halts (TM_from_str "1RB1LF_1LC0LD_0RD1LD_0LB0RE_1RA---_1LD1RG_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_0LD1RD_0RB0LE_1LA---_1RD1LG_0LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_403_05 : ~halts (TM_from_str "1RB1LF_1LC1LD_1LA0RD_0RC1RE_1RC0LG_---1LC_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_403_06 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RE_1LB0LB_1RA1RG_---0RC_1RA0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_403_07 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RC_0LG1LE_1LD0RA_1LA---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_403_08 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RE_1LA0LD_1RB0RF_1RC0RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LE_1RA0RD_1LB0LF_1LC0LG_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_403_09 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RE_1LA0LD_1RB0RG_1RC0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LE_1RA0RD_1LB0LG_1LC0RD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_403_10 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RC_1LB1RG_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD0LC_1RB1LG_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_403_11 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1RC_1LE0RD_0LE0LA_---1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD1LC_1RE0LD_0RE0RA_---1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_403_12 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1RC_1LE0RD_0LE0LA_1RB1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD1LC_1RE0LD_0RE0RA_1LB1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_403_13 : ~halts (TM_from_str "1RB1LG_0LC---_1LD0RC_0LE1LD_1RF1LA_1RC0LC_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_403_14 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE1LD_1RF0LA_0LB1RD_1LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_403_15 : ~halts (TM_from_str "1RB1LG_0LC0RE_1RD0LD_1RE---_1RF0RB_1RG1RF_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_403_16 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LE0LD_0LC---_1LA1LE_0RB0RF_0LC0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_403_17 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LF1LD_1RE0LD_0RE0RF_0RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_403_18 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RC_1LE---_1RA0LF_1RA1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_403_19 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1LF_1LE---_1RA0LF_0RG1LD_0LE1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_403_20 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LE1LF_1LB0LD_1RC1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_403_21 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA1LA_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_403_22 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1RB_1RF1LE_0LF---_0RC0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_403_23 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RD1LA_0LC0RE_1LE0LF_1RD1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_403_24 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LB_1RE0LG_0RA0LF_---0RA_0LD1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
