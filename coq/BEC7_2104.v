(* BEC7_2104.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2104) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2104_00 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD1RE_1LE1RD_0RF0LE_0LD0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD1LE_1RE1LD_0LF0RE_0RD0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2104_01 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD1RA_0LE0RD_0LB---_1LG0LD_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2104_02 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0LG_0LF0LE_---1LC_0RA0LC_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2104_03 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_0RD0LE_0LG1LF_1LD---_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=100 *)
Lemma bec7_2104_04 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD---_0LD1LE_1LF0LE_1RA1LG_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LF_0LD---_0RD1RE_1RF0RE_1LA1RG_0LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_2104_05 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD1LE_0LC0RA_1LC0LF_1LE0LD_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_2104_06 : ~halts (TM_from_str "1RB0RB_0RC0RA_1LC0LD_1LE1LF_1RA1LD_0LG0RF_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_2104_07 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LF0LD_0LE0LF_1LF1LG_1RA1LC_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2104_08 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA0LE_0LG1RF_1LF0LA_1RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2104_09 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LA0LE_0RG1RF_0RE0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RA0RE_0LG1LF_0LE0LE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2104_10 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LD0LC_1LE---_1LF1LC_0RA0RB_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_1RD0RC_1RE---_1RF1RC_0LA0LB_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2104_11 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1RG_0LA1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1LG_0RA1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2104_12 : ~halts (TM_from_str "1RB0RC_0RC---_1LD1RC_1RE1RF_1RA1RF_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_1RD1LC_1LE1LF_1LA1LF_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2104_13 : ~halts (TM_from_str "1RB0RC_1LC---_1LD1RC_1RG0RE_1LF1RE_0LD0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1RD1LC_1LG0LE_1RF1LE_0RD0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2104_14 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RD0LB_0RE0LA_1RG0RF_1RE---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RB_1LD0RB_0LE0RA_1LG0LF_1LE---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2104_15 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RD1RC_0RB1LE_---0LF_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LD_1LD1LC_0LB1RE_---0RF_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2104_16 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LD0RF_0LD1LE_1RE1RA_0RC1LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LG_1RD0LF_0RD1RE_1LE1LA_0LC1RB_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2104_17 : ~halts (TM_from_str "1RB0RC_1RC1RA_0RD1RC_1LE1RC_0LF0RG_0RA0LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_0LD1LC_1RE1LC_0RF0LG_0LA0RE_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2104_18 : ~halts (TM_from_str "1RB0RC_1RC1RB_1LD0RB_1RF0LE_0LD1LE_1RG1RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LG1LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2104_19 : ~halts (TM_from_str "1RB0RD_0LC0RG_---0LD_1LE1RD_1RF0LE_1LC1LB_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LG_---0RD_1RE1LD_1LF0RE_1RC1RB_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2104_20 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RF_1LE0RE_1RB0LE_---1RA_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1LF_1RE0LE_1LB0RE_---1LA_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2104_21 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RE_1RF0LE_0LB0LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LE_1LF0RE_0RB0RG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2104_22 : ~halts (TM_from_str "1RB0RD_0RC1RF_1RD---_1LE0RB_1LG0RF_0RE1LA_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1LD---_1RE0LB_1RG0LF_0LE1RA_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2104_23 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RF_1LE0RF_1RB0LE_1RB1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LF_1RE0LF_1LB0RE_1LB1LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_2104_24 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RG_0RB0LE_1RA0LF_1LE0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1LG_0LB0RE_1LA0RF_1RE0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.
