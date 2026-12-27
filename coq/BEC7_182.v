(* BEC7_182.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 182) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_182_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RB1LD_0LE0LD_0RF1RA_1RG---_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LB1RD_0RE0RD_0LF1LA_1LG---_1LC1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D E [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_182_01 : ~halts (TM_from_str "1RB1RA_1LC0RG_---0LD_0LE0LA_1LF0RC_1RB1LE_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_182_02 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RF1LD_0RE0LD_0LB1RE_0RD0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_1LF1RD_0LE0RD_0RB1LE_0LD0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=10 *)
Lemma bec7_182_03 : ~halts (TM_from_str "1RB1RA_1RC0LG_0LD1LE_1LF1LC_1LC1LB_0RA---_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D A B [0] [1] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_182_04 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LC0LD_1RE1LD_1RF0RF_1RG1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LB_0RC0RD_1LE1RD_1LF0LF_1LG1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_182_05 : ~halts (TM_from_str "1RB1RB_1RC0LG_1RD1RA_0LE---_1RF1RE_1LB0RE_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RG_1LD1LA_0RE---_1LF1LE_1RB0LE_0RB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_182_06 : ~halts (TM_from_str "1RB1RB_1RC0RE_0RD1RC_1LE1RA_1LF0RG_1RC0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LE_0LD1LC_1RE1LA_1RF0LG_1LC0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_182_07 : ~halts (TM_from_str "1RB1RC_0LC0RA_1RD1RC_1LE---_1LF0RE_0LF0LG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_1LD1LC_1RE---_1RF0LE_0RF0RG_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_182_08 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD1RG_1LE0RF_1RA0LF_0LE1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LA_0RD1LG_1RE0LF_1LA0RF_0RE1RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_182_09 : ~halts (TM_from_str "1RB1RC_0RC1RE_1RD0RB_0LB1LG_1LF---_0RG0LF_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1LD0LB_0RB1RG_1RF---_0LG0RF_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_182_10 : ~halts (TM_from_str "1RB1RC_1LA---_1RA0RD_1LE1RD_1RF0LC_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1LA0LD_1RE1LD_1LF0RC_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_182_11 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF0RG_0LA1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF0LG_0RA1LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_182_12 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF0RG_0LA1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF0LG_0RA1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_182_13 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RC_---1RG_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LC_---1LG_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_182_14 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RB1LE_1RC0LE_0RG1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LB1RE_1LC0RE_0LG1LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_182_15 : ~halts (TM_from_str "1RB1RC_1RC1RB_1RD1LC_1LE0RG_0LE1LF_---1LA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LB_1LD1RC_1RE0LG_0RE1RF_---1RA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=101 *)
Lemma bec7_182_16 : ~halts (TM_from_str "1RB1RD_0LB1RC_0RD1RA_1LE0RA_0RA0LF_1LG---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1LC_0LD1LA_1RE0LA_0LA0RF_1RG---_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C G G [1] [0] [1;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_182_17 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RF0LD_1LE1LB_1LB0LG_1RA0RF_---1RB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D F (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [0;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_182_18 : ~halts (TM_from_str "1RB1RD_1LC---_0RA1LB_1RE0RD_1LF1RE_0LG0LF_0RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0LA1RB_1LE0LD_1RF1LE_0RG0RF_0LE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_182_19 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LC_0RE1LB_1RG0RF_1RE---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RC_0LE1RB_1LG0LF_1LE---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_182_20 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RA0LD_0LC1LB_1RB1RF_1RB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_1LA0RD_0RC1RB_1LB1LF_1LB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_182_21 : ~halts (TM_from_str "1RB1RD_1LC0RG_---0LD_1RE0LB_1LF1RE_0RA0LF_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_---0RD_1LE0RB_1RF1LE_0LA0RF_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_182_22 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1RC_0LE0LD_1RF1LE_0RA0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1RD1LC_0RE0RD_1LF1RE_0LA0LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_182_23 : ~halts (TM_from_str "1RB1RD_1RC0LB_0RD---_1LE0RA_1LF1RE_0RG0LF_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RB_0LD---_1RE0LA_1RF1LE_0LG0RF_0RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_182_24 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LF_1RB0LD_1LE0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
