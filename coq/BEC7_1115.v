(* BEC7_1115.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1115) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1115_00 : ~halts (TM_from_str "1RB---_1LC1RE_0LE1LD_0LC0LE_1RA0LF_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1115_01 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_1LF1RE_1LB0LF_1LE0LB_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1115_02 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_1LE0LD_0RE1RF_0RG0LC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_1RE0RD_0LE1LF_0LG0RC_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1115_03 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_0RF0LE_0LD1RG_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_0LF0RE_0RD1LG_0LB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_1115_04 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RA_1LE0RD_0LE0LF_0RA0LG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0LD1LA_1RE0LD_0RE0RF_0LA0RG_1RB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1115_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LF_1LE1RD_0RF0LE_0LC1RB_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RF_1RE1LD_0LF0RE_0RC1LB_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1115_06 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RB_0RE1RD_1LF0RD_0LG0LA_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LB_0LE1LD_1RF0LD_0RG0RA_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1115_07 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0LC_1RE0LD_0RF1RA_1RF0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0RC_1LE0RD_0LF1LA_1LF0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1115_08 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LF_1LE0RF_1LC0RG_0LC1RA_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_0LD0RF_1RE0LF_1RC0LG_0RC1LA_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1115_09 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1LF0LE_0LD1LC_1RG1RA_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LG_1RF0RE_0RD1RC_1LG1LA_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1115_10 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_0RE1LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_0LE1RG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1115_11 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_1LE0LD_0RF0LD_0RB1RF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_1RE0RD_0LF0RD_0LB1LF_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1115_12 : ~halts (TM_from_str "1RB0LA_0LC---_1RF1LD_1RE0RF_1RG0RB_0RD0LG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1LF1RD_1LE0LF_1LG0LB_0LD0RG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1115_13 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RB_0LE---_1LA0RD_1RG1LC_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LB_0RE---_1RA0LD_1LG1RC_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_1115_14 : ~halts (TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA1RF_1LF0RF_0RD1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LA_0RD1LE_1RA1LF_1RF0LF_0LD1LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1115_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA0LD_1RB0RF_1LD1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA0RD_1LB0LF_1RD1LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1115_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_0LD1RF_1LG0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_0RD1LF_1RG0LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1115_17 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LE_---1RF_0LD0RG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RE_---1LF_0RD0LG_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1115_18 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LB_1RB0RF_1LC0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RB_1LB0LF_1RC0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1115_19 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD0LE_1LA1LF_1RF0RD_1LG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD0RE_1RA1RF_1LF0LD_1RG---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_1115_20 : ~halts (TM_from_str "1RB0LA_1LC---_1LE0RD_0RB1RC_1RF0LD_1LA1RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1RE0LD_0LB1LC_1LF0RD_1RA1LG_1LF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1115_21 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0LB_1RF1RD_1LG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0RB_1LF1LD_1RG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1115_22 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF1RB_0RC1RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF1LB_0LC1LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=0011 *)
Lemma bec7_1115_23 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RG1LD_1LE1LA_1LF---_1RC1LC_0LF0RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat D G G [1;1] [0;0] [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1115_24 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0RB1RD_1LA0RF_0RE0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1RA1LD_0LB1LD_1RA0LF_0LE0LG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.
