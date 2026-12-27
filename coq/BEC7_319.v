(* BEC7_319.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 319) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_319_00 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB0RG_0LE0LD_1LF---_0RG1LD_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB0LG_0RE0RD_1RF---_0LG1RD_0LA0LC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [0;0;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_319_01 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_0RE0LA_1RF1RE_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_0LE0RA_1LF1LE_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_319_02 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RG_1RD0RE_1LF0RE_0LF1LA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LG_1LD0LE_1RF0LE_0RF1RA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_319_03 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RG0RE_1RF0RE_1LB1RE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LG0LE_1LF0LE_1RB1LE_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_319_04 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1RC_0RE0LD_0LF1RG_0RB1RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD1LC_0LE0RD_0RF1LG_0LB1LA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_319_05 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LA0RC_1LE0LB_1LG0LF_---1LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_319_06 : ~halts (TM_from_str "1RB1RD_1RC0RF_0RD1RE_1LB1RD_0LA---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0LD1LE_1RB1LD_0RA---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1111 *)
Lemma bec7_319_07 : ~halts (TM_from_str "1RB1RD_1RC0RG_0RD---_1LE1RB_1LF1LE_1RD0LE_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_0LD---_1RE1LB_1RF1RE_1LD0RE_0LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B F (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;1;1] [1;1;1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_319_08 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LA1LE_1LA0LF_---1LG_1LE0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_319_09 : ~halts (TM_from_str "1RB1RD_1RC1LB_1RD0RC_0LD1LE_0LF0LA_1RB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_319_10 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD0RC_0RB1LE_0LA0RC_1LB0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_319_11 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_1LE0LG_1LB0LF_---1LD_1LD0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_319_12 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RD1LC_1LA1RG_1RF1RE_1LB0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0RC_1LD1RC_1RA1LG_1LF1LE_1RB0LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_319_13 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LD1LC_1RA---_0RF0RE_1LG1RF_0LD0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_319_14 : ~halts (TM_from_str "1RB1RE_0RC0RD_1RD---_0RE0LF_1LF0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1LD---_0LE0RF_1RF0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_319_15 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA0LG_1RC---_1LF0RE_0LF0LA_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA0RG_1LC---_1RF0LE_0RF0RA_0LD1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_319_16 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF1RG_---1RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF1LG_---1LG_0RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_319_17 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA1RB_1LA0RF_0LD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA1LB_1RA0LF_0RD1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_319_18 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD0LC_1LE1LC_1RF0RA_0RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD0RC_1RE1RC_1LF0LA_0LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_319_19 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RD0LC_0LB1RE_1LA0RF_0RE0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0LD0RC_0RB1LE_1RA0LF_0LE0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_319_20 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RE_0RD0LF_1LG1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LE_0LD0RF_1RG1RE_---0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_319_21 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RD_1LA1RG_1LF0RE_0LF0LA_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LD_1RA1LG_1RF0LE_0RF0RA_0LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_319_22 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD0RC_0LD1LA_---0RC_0RG0RE_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD0LC_0RD1RA_---0LC_0LG0LE_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_319_23 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LB0LG_1LF0RB_1RA0RF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0LE1RD_1RB0RG_1RF0LB_1LA0LF_1RC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_319_24 : ~halts (TM_from_str "1RB1RF_0LC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
