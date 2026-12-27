(* BEC7_1120.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1120) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1120_00 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RA1LC_0RE1RD_1LF1RE_0LC0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1LA1RC_0LE1LD_1RF1LE_0RC0RF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1120_01 : ~halts (TM_from_str "1RB0RD_1LC---_0LE0RA_1LC1RA_0RF1LE_1RG0LC_1RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_0RE0LA_1RC1LA_0LF1RE_1LG0RC_1LC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1120_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1LC_1RE0LD_0RB1RE_---1RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD1RC_1LE0RD_0LB1LE_---1LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1120_03 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD1RC_0LE0LD_0RF0LC_0RG---_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD1LC_0RE0RD_0LF0RC_0LG---_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1120_04 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_1RA0LG_1LF1RE_0LD0LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LC_1LA0RG_1RF1LE_0RD0RF_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1120_05 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RG0RF_---1RE_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_---1LE_0RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1120_06 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_1LC0LF_1RC0RE_0RA0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1120_07 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_1RE0LG_0RF---_0RB1LF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_1LE0RG_0LF---_0LB1RF_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1120_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1RD_1RB0RF_1LE0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1LD_1LB0LF_1RE0LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1120_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LD0LC_0RE0LB_1RF1RD_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0RD0RC_0LE0RB_1LF1LD_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1120_10 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RB0RF_1RG1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LB0LF_1LG1LE_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1120_11 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RD0RF_1RG1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LD0LF_1LG1LE_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1120_12 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_0LF0RF_1RG0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_0RF0LF_1LG0RC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1120_13 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD1RC_1LA0LD_0RA0LF_0LG1RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD1LC_1RA0RD_0LA0RF_0RG1LA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1120_14 : ~halts (TM_from_str "1RB0RE_1RC0LB_1RD0RG_1LA0RB_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RB_1LD0LG_1RA0LB_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1120_15 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD0RD_1LA1RD_1LF1RE_1LG0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_0LD0LD_1RA1LD_1RF1LE_1RG0RF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_1120_16 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD0RD_1RA0LE_1LD0LF_1RA1LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD0LD_1LA0RE_1RD0RF_1LA1RE_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B E (@nil Sym) (@nil Sym) [0;1;1;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1120_17 : ~halts (TM_from_str "1RB0RF_0RC1LG_1LD0RG_1LE0LB_1RA0LD_0RA1RE_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1120_18 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE0RB_1RB0LE_0RG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE0LB_1LB0RE_0LG---_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1120_19 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD1RD_1LE1RA_1RB0LE_---0RE_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD1LD_1RE1LA_1LB0RE_---0LE_1LB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1120_20 : ~halts (TM_from_str "1RB0RF_1LC---_0RD0LC_1LE1RA_1LC1RE_1RE0RG_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LD0RC_1RE1LA_1RC1LE_1LE0LG_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1120_21 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_0RE1LD_1RA0LA_0RG---_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_0LE1RD_1LA0RA_0LG---_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1120_22 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LC_0RD1RE_0RA0LE_1RA---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD0RC_0LD1LE_0LA0RE_1LA---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1120_23 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD1RD_0RA1LE_0LD0LE_1RG0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD1LD_0LA1RE_0RD0RE_1LG0LE_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1120_24 : ~halts (TM_from_str "1RB0RG_0LB0LC_1RD1RF_0RE1RA_1LC1RE_1LB0RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB0RC_1LD1LF_0LE1LA_1RC1LE_1RB0LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
