(* BEC7_1989.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1989) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1989_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0LC_1RF0RE_1RA1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0RC_1LF0LE_1LA1LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1989_01 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RD0LC_1LB0LE_1RF0RB_1RA0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0LD0RC_1RB0RE_1LF0LB_1LA0RA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1989_02 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD1RD_1LB0RG_1LF0RE_0LF0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_0LD1LD_1RB0LG_1RF0LE_0RF0RA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1989_03 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LC0LD_1RA1LD_1RF1RE_1LC0RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_0RC0RD_1LA1RD_1LF1LE_1RC0LF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1989_04 : ~halts (TM_from_str "1RB0RF_0LB0LC_1RD1RE_1RA0RG_1LB0RE_1LC1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB0RC_1LD1LE_1LA0LG_1RB0LE_1RC1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_1989_05 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LD_1LE0LC_0LF1LC_1RF0RG_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1989_06 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE0LF_1RB0LE_1RG1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE0RF_1LB0RE_1LG1RB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1989_07 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE1LG_1RB0LE_1RG1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE1RG_1LB0RE_1LG1RB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1989_08 : ~halts (TM_from_str "1RB0RF_1LC0LB_---0LD_1RE0RG_1RA1LF_1LD1RF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_---0RD_1LE0LG_1LA1RF_1RD1LF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1989_09 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LF1LD_1RB---_0LB1LB_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1989_10 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RD0LC_1LB1LE_1RA0RG_---1RE_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_0LD0RC_1RB1RE_1LA0LG_---1LE_0RB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1989_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LC0LD_1RA1LD_0RB---_1RG1RF_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RC0RD_1LA1RD_0LB---_1LG1LF_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1989_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD0LC_0RE1LF_0RF---_1LC1RG_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD0RC_0LE1RF_0LF---_1RC1LG_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1011 *)
Lemma bec7_1989_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD0RD_1LE0RB_1RC0LD_1RG1LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD0LD_1RE0LB_1LC0RD_1LG1RA_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1989_14 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LE1RE_1LC0RA_1RG1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RE1LE_1RC0LA_1LG1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1989_15 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LG_1LE1LB_1RA0LD_0RA1RE_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1989_16 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LD1LA_1LE1LB_1RF---_0RD1RA_0RF0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1989_17 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RC_0LE0LD_1LA0LF_1LE---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LC_0RE0RD_1RA0RF_1RE---_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1989_18 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RF_0RE0LD_0LA1LC_1RB1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LF_0LE0RD_0RA1RC_1LB1LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0110 *)
Lemma bec7_1989_19 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD0LC_0LE1LC_0RA1RF_1RA---_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LE_1RD0RC_0RE1RC_0LA1LF_1LA---_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1989_20 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LE1LD_1LC0LF_0RA0LA_1LG0LA_1RD---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1989_21 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RC_0RE0LD_1RF1LA_0LB1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LC_0LE0RD_1LF1RA_0RB1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1989_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB0LE_1RF0RE_1RA---_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB0RE_1LF0LE_1LA---_1LE1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1989_23 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LC_1RF1LF_1RA0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RC_1LF1RF_1LA0LD_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1989_24 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LD_1LD1RF_0RA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RD_1RD1LF_0LA1RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
