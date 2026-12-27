(* BEC7_1124.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1124) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1124_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LF1RC_0RC1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1124_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1RG1LE_0LG0LF_0RC---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1124_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LG1LE_0LF0RD_1LD0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1124_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_1LG1LB_1LF0LA_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1124_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE0RD_0LF---_1LG0LA_1LF1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1124_05 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD1RE_0LD0LA_1RF1RC_0RG---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LC_1LD1LE_0RD0RA_1LF1LC_0LG---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1124_06 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RG_1RE1RD_1LF0RE_0LF0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LG_1LE1LD_1RF0LE_0RF0RA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1124_07 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD---_---1RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD---_---1LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1124_08 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RF_1LE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0LF_1RE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1124_09 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD1RC_1LE1RD_0LA0LE_1RG0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD1LC_1RE1LD_0RA0RE_1LG0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1124_10 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD0LD_1RE1RD_1LF0RE_0LF0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD0RD_1LE1LD_1RF0LE_0RF0RA_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1124_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_0LF0RA_1RD0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1124_12 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD1RC_1LE0RC_0RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD1LC_1RE0LC_0LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1124_13 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF1LD_1LE---_0LB1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1124_14 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD---_1RE0RF_1LA0RG_0RE0LB_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD---_1LE0LF_1RA0LG_0LE0RB_1LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1124_15 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD1RC_1LE0RB_---1LF_1RD0LF_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LG_1LD1LC_1RE0LB_---1RF_1LD0RF_1RA0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1124_16 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LC0LD_1RE1RF_1RA---_1LC0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LD_0RC0RD_1LE1LF_1LA---_1RC0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1124_17 : ~halts (TM_from_str "1RB1LB_1RC0LG_0RD---_1RE0RC_1LF1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_0LD---_1LE0LC_1RF1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1124_18 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD1LG_1RF1LE_0LD1LE_0RB0LC_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1124_19 : ~halts (TM_from_str "1RB1LC_0LA1LG_0LD0LE_0LE---_1RF1LD_1RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1124_20 : ~halts (TM_from_str "1RB1LC_0LA1RA_0RD0LE_---1LE_0LF0LD_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1124_21 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_1LE1LB_1RF1LE_1RG0RF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1124_22 : ~halts (TM_from_str "1RB1LC_1LA0LD_0LB0LG_1RE1LD_0RF0RE_1RB1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E F [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1124_23 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0LD_0LE1LD_1RF0LE_0RF1RB_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1124_24 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LG_0LE---_1RF1LE_0RA0RF_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
