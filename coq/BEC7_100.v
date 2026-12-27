(* BEC7_100.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 100) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_100_00 : ~halts (TM_from_str "1RB0RF_0LC1RE_---1LD_1LA0LG_0RE0RA_0LA1RC_0RF0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_100_01 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RD1RC_1LA1RD_1RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LE_0LD1LC_1RA1LD_1LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_100_02 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1LC_1LE0LG_1RA0LD_0RA1LA_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_100_03 : ~halts (TM_from_str "1RB0RF_0RC0LB_0LD1RE_1LB1RD_0RA1RE_1RG---_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_0RD1LE_1RB1LD_0LA1LE_1LG---_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_100_04 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LC0LD_1LE1LF_1RB1LD_0LG0RA_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_100_05 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE---_1LE1LA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE---_1RE1RA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_100_06 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RE_1RE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LE_1LE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_100_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LG0LD_1RE0LC_1LB0RA_0RE1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RG0RD_1LE0RC_1RB0LA_0LE1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C A [0;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_100_08 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LC1LD_1RD1RE_0RA0LA_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RC1RD_1LD1LE_0LA0RA_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_100_09 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_1LE0LD_1LB1LG_1LC0RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_1RE0RD_1RB1RG_1RC0LC_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_100_10 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_0RA1RB_1RG---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_0LA1LB_1LG---_1RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_100_11 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_---0RA_0RG1RA_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_0LG1LA_1RG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_100_12 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_1RG0RA_0RB1RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_0LB1LA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_100_13 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE1RG_---1LF_1RA0RD_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE1LG_---1RF_1LA0LD_0LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_100_14 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RD0LC_0LE0LF_1RG1LC_1RA0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1LD0RC_0RE0RF_1LG1RC_1LA0LE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_100_15 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD0LD_1RE1LC_0LF0RE_1RA1LB_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_100_16 : ~halts (TM_from_str "1RB0RG_0LC1LC_1LD1RC_1LE0LD_0RF0LD_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RC_1RD1LC_1RE0RD_0LF0RD_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_100_17 : ~halts (TM_from_str "1RB0RG_0LC1RD_1RB1LC_1RA0LE_1LD1LF_---1LD_0RA1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_100_18 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD1RA_1LB1LB_1LF1RE_1LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LE_1RD1LA_1RB1RB_1RF1LE_1RD0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_100_19 : ~halts (TM_from_str "1RB0RG_1LB1RC_0RA1RD_1LE1RD_1LF0LE_0RB0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1LC_0LA1LD_1RE1LD_1RF0RE_0LB0RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_100_20 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RD1RC_1LE0RE_1LF0LG_1RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LD1LC_1RE0LE_1RF0RG_1LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_100_21 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE0LD_1RF1LC_1LB1RE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RE0RD_1LF1RC_1RB1LE_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_100_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LB1RE_1RF0RC_0LA1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_0RB1LE_1LF0LC_0RA1RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_100_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB1RE_1LF1RF_0RB0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB1LE_1RF1LF_0LB0LB_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=01 *)
Lemma bec7_100_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RF1RD_1RC1LE_1LD0LE_1RA0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LF1LD_1LC1RE_1RD0RE_1LA0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A E D [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.
