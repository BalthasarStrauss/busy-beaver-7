(* BEC7_148.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 148) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_148_00 : ~halts (TM_from_str "1RB0RD_0LC---_1RA1LD_1LE1RD_1RC0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1LA1RD_1RE1LD_1LC0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_148_01 : ~halts (TM_from_str "1RB0RD_0LC0LB_0RD1RC_0RE0RF_1LF1RD_1LG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RB_0LD1LC_0LE0LF_1RF1LD_1RG1LA_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_148_02 : ~halts (TM_from_str "1RB0RD_0LC0RB_1RA1LC_1LE0LG_1LF---_1LA0LD_0RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_148_03 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RA_1LE1LF_1RB0LE_1RF0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LA_1RE1RF_1LB0RE_1LF0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_148_04 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RF_1LE0RF_1RB0LE_1RB1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LF_1RE0LF_1LB0RE_1LB1LA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_148_05 : ~halts (TM_from_str "1RB0RD_1LC0LD_0RD0LC_1LB1RE_1RA1RF_0LF1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RD_0LD0RC_1RB1LE_1LA1LF_0RF1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=01 *)
Lemma bec7_148_06 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LC1LD_0LE0RE_1RF0LF_0RA---_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RC1RD_0RE0LE_1LF0RF_0LA---_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=001 *)
Lemma bec7_148_07 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LD1LC_1LE0RF_1RA0LC_0RA1RE_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C F A [0] [0] [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_148_08 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0RF_1LF1LD_1RB0LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_148_09 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD0RF_1RG1LE_1RB0LE_1LF0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD0LF_1LG1RE_1LB0RE_1RF0LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_148_10 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD1RF_0RG1RE_0LF0LE_0RA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD1LF_0LG1LE_0RF0RE_0LA1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_148_11 : ~halts (TM_from_str "1RB0RE_0LB1RC_0LD---_1RA1LD_0RF1RE_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB1LC_0RD---_1LA1RD_0LF1LE_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_148_12 : ~halts (TM_from_str "1RB0RE_0LC0RF_0LD1LC_1RE0LC_1RA0RA_---1LG_0LG0LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_148_13 : ~halts (TM_from_str "1RB0RE_0LC1LD_1LD1LB_1RE1LC_---1LF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=10 *)
Lemma bec7_148_14 : ~halts (TM_from_str "1RB0RE_0RC0LF_1RD1RB_0LE1RB_1RG1LF_0LB0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1LD1LB_0RE1LB_1LG1RF_0RB0LE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F B [0] [0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_148_15 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD0LG_1LE1LF_---0LF_1RC1LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_148_16 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0LG_1RC---_1LF1RE_0LA0LF_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA0RG_1LC---_1RF1LE_0RA0RF_0LD1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_148_17 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1RD_1RB0RF_1LE1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1LD_1LB0LF_1RE1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_148_18 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RD0RF_1RG1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LD0LF_1LG1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_148_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RG0RF_1LD1RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LG0LF_1RD1LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_148_20 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0LC_1RG1RF_0RA---_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0RC_1LG1LF_0LA---_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_148_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0RG_0LC1RF_0RA0RD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0LG_0RC1LF_0LA0LD_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C D [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_148_22 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE1RG_1RA1RF_0RA---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE1LG_1LA1LF_0LA---_0RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_148_23 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RB_1RF1RG_0LD1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LB_1LF1LG_0RD1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_148_24 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD---_1LG0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD---_1RG0RA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
