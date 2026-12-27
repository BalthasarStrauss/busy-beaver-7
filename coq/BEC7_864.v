(* BEC7_864.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 864) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_864_00 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA1RD_0LF0RE_0RD---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA1LD_0RF0LE_0LD---_1RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_864_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA0RA_---1LF_1RF1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA0LA_---1RF_1LF1LG_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_864_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA1LE_1RF0LE_0RD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA1RE_1LF0RE_0LD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_864_03 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA1LF_---0LF_1RG0RA_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA1RF_---0RF_1LG0LA_0LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_864_04 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1LE_1LA1RE_0RD1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1RE_1RA1LE_0LD1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_864_05 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LC_0RD1RF_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RC_0LD1LF_0RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_864_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RF_1LG0RD_---1LE_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LF_1RG0LD_---1RE_0LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_864_07 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RD_1RB0RF_0RG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LD_1LB0LF_0LG---_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_864_08 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1RB_1RB0RF_1RG0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1LB_1LB0LF_1LG0LD_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_864_09 : ~halts (TM_from_str "1RB0LA_1LB1LC_0RD0LG_0RE1LD_1RF1RE_1LG0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0LD0RG_0LE1RD_1LF1LE_1RG0LD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A C [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_864_10 : ~halts (TM_from_str "1RB0LA_1LC---_1LD1LD_0RE0LG_1RF1RE_1LG0RD_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1RD1RD_0LE0RG_1LF1LE_1RG0LD_0LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_864_11 : ~halts (TM_from_str "1RB0LA_1LC0RC_1LD1LA_0RE---_1RG1RF_1RE0RF_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1RD1RA_0LE---_1LG1LF_1LE0LF_0RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_864_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0LG_0RC1RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0RG_0LC1LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=0011 *)
Lemma bec7_864_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RF1RE_1RF0RB_1RG0RG_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LF1LE_1LF0LB_1LG0LG_1LB1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_864_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_0RB0RE_1LA1RG_---0RG_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LF1RA_0LB0LE_1RA1LG_---0LG_1LE0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_864_15 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LD1RC_0RB0LD_1LC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1RD1LC_0LB0RD_1RC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_864_16 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD1RB_0LE0LD_1RE0RB_1LD1RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD1LB_0RE0RD_1LE0LB_1RD1LG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_864_17 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LD0RG_1LB0LE_1LB1LF_0LB---_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_864_18 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD---_1LB0RE_0RF1LE_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD---_1RB0LE_0LF1RE_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_864_19 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RC0LD_0RF0RE_1RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0LC_1LC0RD_0LF0LE_1LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_864_20 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LD0LD_1RE1LA_1RF1LE_0LD0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_864_21 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD0LF_0RE0LD_1LC1RE_1RG1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD0RF_0LE0RD_1RC1LE_1LG1LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_864_22 : ~halts (TM_from_str "1RB0LC_0RC---_0RD1RD_1LE0RD_0LA0LF_1LG0LF_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_864_23 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RF_1LE0LA_0RD0LE_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LF_1RE0RA_0LD0RE_0LG1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_864_24 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD1RF_1LE0LF_1RB0LE_0RG1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LD_1RD1LF_1RE0RF_1LB0RE_0LG1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.
