(* BEC7_484.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 484) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_484_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RD1LC_0RG0RE_0RF1RE_1LB1RF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LD1RC_0LG0LE_0LF1LE_1RB1LF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_484_01 : ~halts (TM_from_str "1RB---_0LC0RA_1RE1RD_1RC0LG_1LF0RE_0LF0LD_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_1LE1LD_1LC0RG_1RF0LE_0RF0RD_0LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_484_02 : ~halts (TM_from_str "1RB---_0LC1LB_0LE0RD_1RC1LC_0LF1LA_1RG0LF_0RG1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_484_03 : ~halts (TM_from_str "1RB---_0LC1LE_1LD1LB_1LA0LB_1RF0LE_0RF0RG_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_484_04 : ~halts (TM_from_str "1RB---_0LC1RG_0LC0LD_1RE1LD_1RA0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_0RC0RD_1LE1RD_1LA0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_484_05 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LB_1RE0RF_1LF0RG_0LB1LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RB_1LE0LF_1RF0LG_0RB1RB_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_484_06 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RC_0LD1LE_1RF0LG_1LC1RE_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LC_0RD1RE_1LF0RG_1RC1LE_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_484_07 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RF_1LD0LE_1LF1LG_1RB1LF_1RD1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_484_08 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1LG_0LB0LE_0LF1LA_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_484_09 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RG_1LE1RC_0LF0LE_0RG0RC_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LG_1RE1LC_0RF0RE_0LG0LC_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_484_10 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RA_1LE0LD_0RG1RF_1LD1RF_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LA_1RE0RD_0LG1LF_1RD1LF_0LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_484_11 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LF_0LE0LD_0RA0LC_0RG0RD_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1RF_0RE0RD_0LA0RC_0LG0LD_0LD1LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat B E (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_484_12 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LB_1LE0LD_0LF1LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_484_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1LF0RF_0RG1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1RF0LF_0LG1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_484_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1RB_1RF1RA_1LC0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1LB_1LF1LA_1RC0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_484_15 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_0RD1RE_0RF1LE_0RG1LA_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_0LD1LE_0LF1RE_0LG1RA_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_484_16 : ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_0RD1LA_1LF1RB_1LF0LG_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_484_17 : ~halts (TM_from_str "1RB---_1LC0RD_1RD1LB_0LE1RC_0RE1RF_1LG0RA_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LD1RB_0RE1LC_0LE1LF_1RG0LA_1RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_484_18 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0RD_1RC0RD_0RB0LF_0LE1LG_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE0LD_1LC0LD_0LB0RF_0RE1RG_0LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_484_19 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RD1RE_0RF1LB_0RG0LA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LD1LE_0LF1RB_0LG0RA_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_484_20 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0LC_1RG1RF_1LE0RG_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0RC_1LG1LF_1RE0LG_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_484_21 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RG_1RA0RF_1RD---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LG_1LA0LF_1LD---_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_484_22 : ~halts (TM_from_str "1RB---_1LC1RD_0LE0RD_0RA1LC_0RF1LE_1RG0LC_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RE0LD_0LA1RC_0LF1RE_1LG0RC_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_484_23 : ~halts (TM_from_str "1RB---_1LC1RF_0LG0LD_0LE1LE_1LA1LD_0RB0RF_1RD0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_484_24 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LB_1RE0LE_0LF1LF_1LA1LE_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
