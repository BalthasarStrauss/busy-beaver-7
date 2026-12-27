(* BEC7_1918.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1918) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1918_00 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LD1LB_1RE1LA_0RF0RD_1LG---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_1RD1RB_1LE1RA_0LF0LD_1RG---_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1918_01 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RF1LD_1LE---_1LC0LB_1LA0RB_1RB0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1918_02 : ~halts (TM_from_str "1RB0LA_0LC1LD_1RD1LA_1RF1RE_0RG0RC_1RB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RD_1LD1RA_1LF1LE_0LG0LC_1LB0LB_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1918_03 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RG_1LE1RD_0LF0LE_0RA0LF_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LG_1RE1LD_0RF0RE_0LA0RF_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1918_04 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA1RD_1LA0RE_1LC1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LE_1RA1LD_1RA0LE_1RC1LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1918_05 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA1RD_0LF0RE_0RD---_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA1LD_0RF0LE_0LD---_1RC1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1918_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LE_1LA0RA_0RF1RG_1RE---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RE_1RA0LA_0LF1LG_1LE---_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1918_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1RB0RF_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1LB0LF_0LG0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1918_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RF_1LG0RD_---1LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LF_1RG0LD_---1RG_0RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1918_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RB_1RB1RF_1LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LB_1LB1LF_1RD0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1918_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RE_1RF0LD_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LE_1LF0RD_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1918_11 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RG_0RD1RF_1LB0RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LG_0LD1LF_1RB0LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1918_12 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_---1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LB_---1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1918_13 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_0RG1RF_1RB0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LB_0LG1LF_1LB0RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=0001 *)
Lemma bec7_1918_14 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RF_0LF0RE_1RG1LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LF_0RF0LE_1LG1RC_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1] [0] [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1918_15 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD0RE_1LA---_1LF1LD_1RB0RG_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD0LE_1RA---_1RF1RD_1LB0LG_1LE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1918_16 : ~halts (TM_from_str "1RB0LA_1LB0RC_1LE0LD_1LA1RD_0LF---_1RD0RG_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0LC_1RE0RD_1RA1LD_0RF---_1LD0LG_1LF1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1918_17 : ~halts (TM_from_str "1RB0LA_1LC0LD_---1LA_1RB1RE_0RF1RD_0RD1RG_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_---1RA_1LB1LE_0LF1LD_0LD1LG_1RD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1918_18 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0LF_1RB1RG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0RF_1LB1LG_0LC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1918_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_0RB1LC_---1RF_1LG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LE1RA_0LB1RC_---1LF_1RG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1918_20 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_1LA1RD_0RF1RG_---0RB_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_1RA1LD_0LF1LG_---0LB_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1918_21 : ~halts (TM_from_str "1RB0LA_1LC1LB_1LD1RC_---0LE_0LF1LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_1918_22 : ~halts (TM_from_str "1RB0LA_1RC1LF_0RD1RB_0LE0RE_1LA0RA_---1LG_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RF_0LD1LB_0RE0LE_1RA0LA_---1RG_1RF1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1918_23 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF1LG_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1918_24 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LG0LD_1RE1LD_0RF0RE_1LA1RF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
