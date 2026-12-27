(* BEC7_632.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 632) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_632_00 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RD0LC_1RE0RF_0LA0RB_1RG---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_0LD0RC_1LE0LF_0RA0LB_1LG---_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_632_01 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD0RA_1LA---_1LF1RE_0LG0LG_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD0LA_1RA---_1RF1LE_0RG0RG_1RB0RC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B G (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_632_02 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RC_0LA1LD_1RB1LB_1LE1LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_632_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1LE_0LD1LA_1LC0LG_0LA0RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_632_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1LG_1LD1LE_1LA1LC_0RB1RA_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_632_05 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RB1LE_1RG0LF_1LA---_0LG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_632_06 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1RF0LG_0LG1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_632_07 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RG_1LA1RC_---0LF_1LB0LB_1LA0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_632_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RF_1LA0RC_0LB1LD_1RD---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LF_1RA0LC_0RB1RD_1LD---_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_632_09 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LF1LD_0RB1LG_0RB1RA_1LA0RB_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_632_10 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RF1RD_0RE---_1RC0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_1LF1LD_0LE---_1LC0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_632_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA1LD_0RB1LB_0RC0LE_1LA1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_632_12 : ~halts (TM_from_str "1RB0LF_1LC1LF_---1LD_1RE0RD_0LC1LA_1RG0LB_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_632_13 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RC1RD_0LG1RE_1LF0RB_---0LD_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_632_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RG_1LE0RD_0LE0LF_1RA1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1LG_1RE0LD_0RE0RF_1LA1RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_632_15 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0LE_0LF1LC_0LD---_1LA0LG_0RB1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_632_16 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_632_17 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0RF0LA_0LG1LA_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_632_18 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD1LA_1RE1LD_0LC0RE_1LG0LB_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_632_19 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RB_1LE0RD_0LE0LA_1LA0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0LB_1RE0LD_0RE0RA_1RA0LB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_632_20 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LA1LF_0RB0LC_0LE---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_632_21 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA0LD_1LE1LG_0LC---_0RB1LE_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_632_22 : ~halts (TM_from_str "1RB0LG_0RC0RD_0LD---_0RE1RA_1RF0LB_1LA1RE_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_0RD---_0LE1LA_1LF0RB_1RA1LE_1RF0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_632_23 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0LC_0RD1RE_0LE1LF_0LA0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_632_24 : ~halts (TM_from_str "1RB0LG_1LC1LC_1LF0LD_1RE1LD_0RC0RE_1LA---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
