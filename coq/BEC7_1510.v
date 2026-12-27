(* BEC7_1510.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1510) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1510_00 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RC_0LD0LE_1RA1LE_0LF0RG_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LC_0RD0RE_1LA1RE_0RF0LG_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1510_01 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD1LE_0LA1LC_1RB1LE_0LG---_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1510_02 : ~halts (TM_from_str "1RB1RF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_1LA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_1RA0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1510_03 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RE_1LE0LD_1RA0RF_0RE0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0LE_1RE0RD_1LA0LF_0LE0RG_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [0;1;0;0] [0;0;1;0] [1;0;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1510_04 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0RD_1LE0LD_1RF1LD_---0RG_1RA0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1510_05 : ~halts (TM_from_str "1RB1RF_1RC1LE_0RD1RF_1LA---_0RF1RE_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RE_0LD1LF_1RA---_0LF1LE_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1510_06 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD1LC_1RA0LE_0LC1LB_1LD0RF_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1510_07 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0RD_1RA1LE_1RC0LE_1LA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0LD_1LA1RE_1LC0RE_1RA0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1510_08 : ~halts (TM_from_str "1RB1RF_1RC1RA_0RD---_1LE0RD_0LE0LF_0RA0LG_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0LD---_1RE0LD_0RE0RF_0LA0RG_1LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1510_09 : ~halts (TM_from_str "1RB1RF_1RC1RC_0RD0RG_1LE1RD_0LE1LA_1LE0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LC_0LD0LG_1RE1LD_0RE1RA_1RE0LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1510_10 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RD_1LE1RD_---1RF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1RB0LD_1RE1LD_---1LF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1510_11 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD0RE_0RF1LB_---1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD0LE_0LF1RB_---1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1510_12 : ~halts (TM_from_str "1RB1RF_1RC1RF_1RD---_1LE1RD_1LF0LE_0RB0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LF_1LD---_1RE1LD_1RF0RE_0LB0LG_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1510_13 : ~halts (TM_from_str "1RB1RG_0LB0LC_1RD1RF_0RE1RA_1LC1RE_1LB0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB0RC_1LD1LF_0LE1LA_1RC1LE_1RB0LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1510_14 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD---_1LE1RD_1RF1LA_0LF1LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD---_1RE1LD_1LF1RA_0RF1RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=10 *)
Lemma bec7_1510_15 : ~halts (TM_from_str "1RB1RG_0LC---_0RE1LD_0LC0LD_1RF0RD_0RG1RC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LE1RD_0RC0RD_1LF0LD_0LG1LC_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1510_16 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0RG_1LE1RC_0LF0LE_0RG1LD_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1LD0LG_1RE1LC_0RF0RE_0LG1RD_0LA1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1510_17 : ~halts (TM_from_str "1RB1RG_1LC---_0LF1RD_1LE0RD_0LE0LF_1RF0RG_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0RF1LD_1RE0LD_0RE0RF_1LF0LG_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1510_18 : ~halts (TM_from_str "1RB1RG_1LC---_1LD0LC_0RE1RA_0RF1RD_1LC1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD0RC_0LE1LA_0LF1LD_1RC1LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1510_19 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_1LE0LD_0RE1RF_0RG0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_1RE0RD_0LE1LF_0LG0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1510_20 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RA1RD_1RC1LE_1RA0LF_0LE1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_0LA1LD_1LC1RE_1LA0RF_0RE1RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1510_21 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE0LD_1RF1LC_0LE0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE0RD_1LF1RC_0RE0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1510_22 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1RB_1RF1RA_0RA---_1LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1LB_1LF1LA_0LA---_1RG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1510_23 : ~halts (TM_from_str "1RB1RG_1LC1RG_1RD1RC_1LE0RC_1RA0LF_0LE1LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LG_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1510_24 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0RG_1LE1RC_1LF1RE_0RD0LF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0LD0LG_1RE1LC_1RF1LE_0LD0RF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
