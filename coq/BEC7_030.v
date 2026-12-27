(* BEC7_030.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 30) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_030_00 : ~halts (TM_from_str "1RB0RB_0RC0RD_1LA1RG_1LE0RD_0LE0LF_1RA0RC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LD_1RA1LG_1RE0LD_0RE0RF_1LA0LC_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_030_01 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LF_1LE1RD_0LF0LE_0RA1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LG_1LD0RF_1RE1LD_0RF0RE_0LA1RE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_030_02 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LF0LD_1LE0RB_1RA---_0LE0LG_0LF0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_030_03 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0RD_0RC1LA_1RC0LF_1LE1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_030_04 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD---_1LE0LF_1LG1LF_0LD0RA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_030_05 : ~halts (TM_from_str "1RB0RC_0LC0RG_0RD1RC_1LE1RD_0LF0LE_1RA1LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_0LD1LC_1RE1LD_0RF0RE_1LA1RF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_030_06 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0RA_0LE1LE_1LF1LC_1LG0LA_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_030_07 : ~halts (TM_from_str "1RB0RC_1RC1RB_1LD0RB_1RF0LE_0LD1LE_1RG0LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LG0RB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_030_08 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LA1RC_1LE1RD_1LA0LE_0RC0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_0RA1LC_1RE1LD_1RA0RE_0LC0LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_030_09 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RC_1LE0RG_1LF1LE_1RD0LF_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_0LD1LC_1RE0LG_1RF1RE_1LD0RF_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_030_10 : ~halts (TM_from_str "1RB0RE_0LC1RG_0LC0LD_1RA1LD_1RF1RE_1LC0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LG_0RC0RD_1LA1RD_1LF1LE_1RC0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_030_11 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LC1LD_0LA0LG_1RA1LF_0LE1LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_030_12 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD0LC_0RE0LC_1RA1RF_0RA---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD0RC_0LE0RC_1LA1LF_0LA---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_030_13 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RE0LD_1RA0LC_0RF---_1LA1RG_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LE0RD_1LA0RC_0LF---_1RA1LG_1LE0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_030_14 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB0LE_1LF1RG_1RG---_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB0RE_1RF1LG_1LG---_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_030_15 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RD0LC_1LB0LE_1RF1LE_1RA0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0LD0RC_1RB0RE_1LF1RE_1LA0RA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_030_16 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RD_1LA1RD_1LF1RE_1LG0LF_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LD_1RA1LD_1RF1LE_1RG0RF_0LG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_030_17 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RD0LC_0LE0RF_0RF1LC_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1LD0RC_0RE0LF_0LF1RC_1LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_030_18 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD1RC_1LE0LD_0RF0RB_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RA_1RD1LC_1RE0RD_0LF0LB_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=110 *)
Lemma bec7_030_19 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RD1LD_1LB0RE_---0RF_0RA0LC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RD_1LD1RD_1RB0LE_---0LF_0LA0RC_1LA1LF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;1;1] [1;1;0] [0;1;0] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_030_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LE1RD_1LC1RF_1LA0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RE1LD_1RC1LF_1RA0LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_030_21 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RB_1LA0LE_0LD1LE_1RF1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LB_1RA0RE_0RD1RE_1LF1LA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_030_22 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RG_1RE1RD_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LG_1LE1LD_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_030_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1RE1LF_1RB1RA_1RE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_030_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA0LD_0RE1RF_1LC0LF_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
