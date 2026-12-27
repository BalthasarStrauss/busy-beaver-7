(* BEC7_480.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 480) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_480_00 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_1LE0LF_1RE1LC_0LA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_480_01 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RD0LD_1LB1RE_0LA0RF_1RF0RE_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_480_02 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0LC_0RE0LB_1RF---_0RG0RD_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0RC_0LE0RB_1LF---_0LG0LD_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_480_03 : ~halts (TM_from_str "1RB1LG_1LC1RC_1LD1LC_1RE0LD_0RE0RF_1LA1RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_480_04 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RB_1RE0LE_1LF1LD_1LA1RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_480_05 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RB_1LA0LE_0LD1LC_1RC1RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LB_1RA0RE_0RD1RC_1LC1LA_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_480_06 : ~halts (TM_from_str "1RB1RA_0LC0RD_1RA1RD_1LE0RG_0RA1LF_1LE0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0LD_1LA1LD_1RE0LG_0LA1RF_1RE0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_480_07 : ~halts (TM_from_str "1RB1RA_1LC0LE_---1LD_1RB0LD_0RF1RE_0RA1RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_---1RD_1LB0RD_0LF1LE_0LA1LG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_480_08 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RD1LB_1RG1RE_0RF0RD_1RC0LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_0LD1RB_1LG1LE_0LF0LD_1LC0RB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_480_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_0RG1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_0LG1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_480_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_0LE1LD_1RC0LD_0RG0RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_0RE1RD_1LC0RD_0LG0LB_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_480_11 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0RE1LF_1RF---_1RD1LG_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0LE1RF_1LF---_1LD1RG_1RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_480_12 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RB0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LB0LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_480_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RA1RF_1RA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1LA1LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_480_14 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LE0RD_1RC0RD_0RB0LF_0LE1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1RE0LD_1LC0LD_0LB0RF_0RE1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_480_15 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LC1LD_0RD1RE_1RF1LE_---1RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RC1RD_0LD1LE_1LF1RE_---1LA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_480_16 : ~halts (TM_from_str "1RB1RB_1LC0RG_1RD1RC_1LE0LG_1RA1LF_1RC0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1LD1LC_1RE0RG_1LA1RF_1LC0RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_480_17 : ~halts (TM_from_str "1RB1RB_1LC1RB_1LD0LC_1RE0RG_1LA0RF_1RD---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LB_1RD0RC_1LE0LG_1RA0LF_1LD---_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_480_18 : ~halts (TM_from_str "1RB1RB_1RC---_1RD1RA_1RE1RD_1LF0RD_1RC0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC---_1LD1LA_1LE1LD_1RF0LD_1LC0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_480_19 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD1RC_1LE0LG_1RA1LF_1RC0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_1LD1LC_1RE0RG_1LA1RF_1LC0RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_480_20 : ~halts (TM_from_str "1RB1RC_0LC0RE_0RF1LD_0LE1LB_1RA0LG_0RC---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_480_21 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF0RG_1LD1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF0LG_1RD1LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_480_22 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF0RG_1LD1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF0LG_1RD1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=111 *)
Lemma bec7_480_23 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0LB_1RA0RE_1RC---_1RE1LG_0RC1LA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat G D (@nil Sym) (@nil Sym) [1;1;0] [1;1;1] [1;0;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_480_24 : ~halts (TM_from_str "1RB1RC_1LC1RA_0RA1LD_1RA1LE_---0RF_1LG1RF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LA_0LA1RD_1LA1RE_---0LF_1RG1LF_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
