(* BEC7_436.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 436) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_436_00 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_1RF1LE_---1LC_0LF0LG_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_436_01 : ~halts (TM_from_str "1RB0RD_0LC0RB_1RA1LC_1LE1LG_1LF---_1LA0LD_1LF1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_436_02 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD1RC_0LE0LD_0LB1LA_0RG---_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD1LC_0RE0RD_0RB1RA_0LG---_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_436_03 : ~halts (TM_from_str "1RB0RD_1LC---_1RA1LC_0RE1RD_1LF0RE_0LF1LG_1RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1LA1RC_0LE1LD_1RF0LE_0RF1RG_1LG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_436_04 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RC1LB_0LE0RA_1LF---_1LE0LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_436_05 : ~halts (TM_from_str "1RB0RD_1LC1RC_---1RD_0RG0LE_0LA1LF_1RG1LD_1RB1LG") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E G (@nil Sym) (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_436_06 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LD_0LF0LG_1RA1LD_---1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_436_07 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_436_08 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_0RB1LE_0LG0LF_0RE---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_436_09 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_436_10 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD1LF_1RG1LE_1RB0LE_1LA0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD1RF_1LG1RE_1LB0RE_1RA0LF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_436_11 : ~halts (TM_from_str "1RB0RE_0LC0LD_1LE1LD_0LB1LG_1RF1LE_0RA0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_436_12 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RA1LD_0LE1LD_1RA0LF_1RA1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_436_13 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_0RG0RF_1RD1RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_0LG0LF_1LD1LE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_436_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1RD_1RB0RF_1LA1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1LD_1LB0LF_1RA1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_436_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RE0LD_1LB0LD_0LB0RF_0RD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LE0RD_1RB0RD_0RB0LF_0LD1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_436_16 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA0RF_1RA1RF_0RG1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA0LF_1LA1LF_0LG1RB_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_436_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0LE1LF_0RF1LD_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0RE1RF_0LF1RD_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_436_18 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD---_1LG0LA_0RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD---_1RG0RA_0LG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_436_19 : ~halts (TM_from_str "1RB0RE_1LC1RD_1RC1LB_---0RE_0LF0RA_1LF0LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_436_20 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LF_0LA0RG_1LD1LF_1LC1LA_0RD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_436_21 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RD_1LA0RG_1LF1RE_0LA0LF_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LD_1RA0LG_1RF1LE_0RA0RF_1LE1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_436_22 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RA_1LE1RD_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LA_1RE1LD_0LF0RE_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_436_23 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1LD1RE_---1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1RD1LE_---1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_436_24 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD1RA_1LB0LB_1LD1RD_1RG0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD1LA_1RB0RB_1RD1LD_1LG0LC_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C E (@nil Sym) (@nil Sym) [1;0;1] [1;0;0] [0;1;1] [1] 5000%N. Qed.
