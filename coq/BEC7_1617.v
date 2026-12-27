(* BEC7_1617.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1617) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1617_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1RB0LF_---1LG_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1617_01 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1LF0LF_1LB1LD_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1617_02 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LF_1LG0LD_1LE0LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1617_03 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD0RC_0RB1LE_1RD0LA_1LB0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1617_04 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_1LE0LD_1LA0LF_---1LD_1RC1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1617_05 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LD0RB_1RF0LE_0LD1LC_---1RB_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_1RD0LB_1LF0RE_0RD1RC_---1LB_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1617_06 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0RF_1RF1LE_1RC0LE_1LG---_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD0LF_1LF1RE_1LC0RE_1RG---_0LB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1617_07 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD1RF_0RG1LE_1RC0LE_1LF0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD1LF_0LG1RE_1LC0RE_1RF0LB_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1617_08 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD---_1LE0RD_0LE1LA_0RG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1RD---_1RE0LD_0RE1RA_0LG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1617_09 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RD1LC_1LE0RE_1RF1RA_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0RC_1LD1RC_1RE0LE_1LF1LA_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1617_10 : ~halts (TM_from_str "1RB1RE_0LC0RE_1LD1LC_1RA1RG_0LF0RE_1RA---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1617_11 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1RG_1RD1LA_1LF0RE_0LF1LA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1LG_1LD1RA_1RF0LE_0RF1RA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1617_12 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA1LD_0LB0LF_1RD---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1617_13 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_0LC1LB_---1RB_1RB0RG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA0RD_0RC1RB_---1LB_1LB0LG_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1617_14 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RE0LC_0LE0RF_1RG---_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LE0RC_0RE0LF_1LG---_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1617_15 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1RC_1LE0LD_0RA0RG_0RA---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1LC_1RE0RD_0LA0LG_0LA---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1617_16 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LD1LB_1LE1LC_1RF1LE_0RA0RF_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1617_17 : ~halts (TM_from_str "1RB1RF_0RC---_0LD1RC_1RE1RF_1LA1RB_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0RD1LC_1LE1LF_1RA1LB_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1617_18 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD0RE_1LB1RD_---1LF_1RG0RA_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD0LE_1RB1LD_---1RF_1LG0LA_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1617_19 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA1RC_1RC1RE_1RD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RD_1RA1LC_1LC1LE_1LD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1617_20 : ~halts (TM_from_str "1RB1RF_0RC1RA_1RD---_1LE1RD_0LF0LE_0RA0LG_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LA_1LD---_1RE1LD_0RF0RE_0LA0RG_1LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1617_21 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE0RD_1RB0LE_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE0LD_1LB0RE_0RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1617_22 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1LD1RE_---1LC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1RD1LE_---1RC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1617_23 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD1RA_1LE0LA_0RD0LE_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RD1LA_1RE0RA_0LD0RE_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1617_24 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_0LA0RB_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_0RA0LB_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
