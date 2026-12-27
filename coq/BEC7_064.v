(* BEC7_064.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 64) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_064_00 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RF_0RD1RF_1RB0LG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LF_0LD1LF_1LB0RG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_064_01 : ~halts (TM_from_str "1RB0LA_1LC0LB_1LD0LB_1RE---_1RF1LE_1RG0RF_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_064_02 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LE0LD_1LA1RE_1RD0RF_0RD0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_0RE0RD_1RA1LE_1LD0LF_0LD0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_064_03 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RD0LC_1RE1LB_1RG0RB_1LA1RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LD0RC_1LE1RB_1LG0LB_1RA1LF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_064_04 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RD1LB_1LA1RE_1RD1RF_1RB1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_1LD1RB_1RA1LE_1LD1LF_1LB1RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_064_05 : ~halts (TM_from_str "1RB0LB_1RC---_0RD1RF_1LE0RC_1LF0LA_1RD0LG_1LF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_064_06 : ~halts (TM_from_str "1RB0LB_1RC0RB_0LD1RB_1LE1LD_1RC1LF_---0LG_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D B C [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_064_07 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LD0RC_0RB1LE_0LF1RA_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_064_08 : ~halts (TM_from_str "1RB0LB_1RC1RD_0RD---_1LE0RB_1LF1RE_0RG0LF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LD_0LD---_1RE0LB_1RF1LE_0LG0RF_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_064_09 : ~halts (TM_from_str "1RB0LC_1LA0LG_0LD0RC_0RE---_0RF0RE_1LG1RE_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RG_0RD0LC_0LE---_0LF0LE_1RG1LE_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B G [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_064_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0RF_0LB---_0LA0RG_1LB1RC_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0LF_0RB---_0RA0LG_1RB1LC_1RC1LG")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [1;0] [1;1] [1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_064_11 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD1RA_1LB0RE_1RD1RF_1RD---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD1LA_1RB0LE_1LD1LF_1LD---_0RB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_064_12 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RC_1RA1RE_0RF1LA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LC_1LA1LE_0LF1RA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_064_13 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LE0LD_1LA1LF_0RB1RA_1LA1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_064_14 : ~halts (TM_from_str "1RB0LD_1LC1LF_0LB1LD_1RE1LD_1RC0RE_0LG0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_064_15 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_1LE1LG_1RF1LE_1RB0RF_---0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_064_16 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RG_1LE1LD_1RF0LC_---1RB_1LA0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_064_17 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_0LG1RF_1RB---_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_0RG1LF_1LB---_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_064_18 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1RA_1LA0RF_0LA1LD_1RD1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD1LA_1RA0LF_0RA1RD_1LD1LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_064_19 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RG1LD_0RE1LA_---0LF_1LB0RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_064_20 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0RG_1LA0RC_1RF---_1LB1RF_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD0LG_1RA0LC_1LF---_1RB1LF_1RE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_064_21 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RG_1LA0LD_1LD0RA_1RE1RA_0RA---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_064_22 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RE0LD_0LB1LA_1LG1RF_1LC0RF_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_064_23 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD1RA_1LE1LG_1LA1LF_1LA1LD_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_064_24 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA0RC_0LA1LD_---1LG_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA0LC_0RA1RD_---1RG_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
