(* BEC7_160.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 160) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_160_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RA0LD_1LE0RD_1LB1RG_1RB0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1LA0RD_1RE0LD_1RB1LG_1LB0LG_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D E [0] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_160_01 : ~halts (TM_from_str "1RB1RA_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RG---_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LG---_0RA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_160_02 : ~halts (TM_from_str "1RB1RA_1LC1RG_0RF1LD_0LE0LD_0LC0RC_0RA---_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LG_0LF1RD_0RE0RD_0RC0LC_0LA---_0LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_160_03 : ~halts (TM_from_str "1RB1RB_0RC---_1LD1RA_1LE0RG_0RC0LF_0LE0RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC---_1RD1LA_1RE0LG_0LC0RF_0RE0LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_160_04 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LD1LC_0RE0LG_1LF---_1RA0RA_0LE1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_160_05 : ~halts (TM_from_str "1RB1RC_0LC1LE_1LD1RC_0RB0LD_1RF0RF_1LA0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RE_1RD1LC_0LB0RD_1LF0LF_1RA0LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_160_06 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LD0LC_0RA1RB_1LF0RG_1LC1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LE_1RD0RC_0LA1LB_1RF0LG_1RC1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_160_07 : ~halts (TM_from_str "1RB1RC_0RC1RA_0LD0RD_1LE1LF_1RB0LE_---1RG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LA_0RD0LD_1RE1RF_1LB0RE_---1LG_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_160_08 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD1RA_1LE0RE_1LF0LF_1LB0LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_0LD1LA_1RE0LE_1RF0RF_1RB0RF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_160_09 : ~halts (TM_from_str "1RB1RC_1LA---_1LD1RC_0LE0LD_1RE0RF_0LG1RF_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1RD1LC_0RE0RD_1LE0LF_0RG1LF_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_160_10 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LE0RD_0RC---_0LE1LA_1LG1RF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1RE0LD_0LC---_0RE1RA_1RG1LF_1LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_160_11 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RE1RF_0LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LE1LF_0RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_160_12 : ~halts (TM_from_str "1RB1RC_1LC0LB_0RE1RD_1LB1RD_0RG1LF_0RA---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RB_0LE1LD_1RB1LD_0LG1RF_0LA---_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_160_13 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LC0LD_0LE---_1RF1LE_1RG0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LB_0RC0RD_0RE---_1LF1RE_1LG0LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_160_14 : ~halts (TM_from_str "1RB1RC_1LC0RB_1RA0LD_1RA0LE_0LG1LF_1LE0RC_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_160_15 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LB0LC_---0RA_1RB0LG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_1LE0RD_1RB0RC_---0LA_1LB0RG_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_160_16 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0RC_0LD1LA_0RF0RG_1LD1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD0LC_0RD1RA_0LF0LG_1RD1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_160_17 : ~halts (TM_from_str "1RB1RD_0RC---_0LD0RG_0RE0LC_1LF1RA_1LD0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0RD0LG_0LE0RC_1RF1LA_1RD0LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_160_18 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1RD_0RF1LE_1LB1RE_0RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1LD_0LF1RE_1RB1LE_0LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_160_19 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0RD_---0LE_1RF1LE_0LG0RF_0RC1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_160_20 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RF1RD_1LE0RD_0LE1LA_---1RG_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LC_0LF1LD_1RE0LD_0RE1RA_---1LG_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_160_21 : ~halts (TM_from_str "1RB1RD_1RC0RD_0LA1RB_1LE0RG_0LF0LE_1RF0RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LD_0RA1LB_1RE0LG_0RF0RE_1LF0LB_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_160_22 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LA1LE_0LF0RD_---1LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_160_23 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LF_0LB1LA_---1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_160_24 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LE0LG_1LF0LB_1RC1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
