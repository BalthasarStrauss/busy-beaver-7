(* BEC7_2120.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2120) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2120_00 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB1RE_1LF0LE_1LB0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2120_01 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0LB_1LA1LF_0LE1LG_0RD1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2120_02 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_---0LF_1LB0LG_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2120_03 : ~halts (TM_from_str "1RB---_1RC1LG_0RD1LC_1LB1LE_1RF0LE_0RF1RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=001 *)
Lemma bec7_2120_04 : ~halts (TM_from_str "1RB---_1RC1RD_0LD0RC_0RB1LE_0LG1LF_1LG---_1LB0LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat F C C [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_2120_05 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RB_0LE---_1LA0RD_1RG0RF_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LB_0RE---_1RA0LD_1LG0LF_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2120_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LE_1LA0LF_0RF0RD_1RE0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RE_1RA0RF_0LF0LD_1LE0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_2120_07 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD0RD_0RG1LE_1LA0LE_0RF1RB_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2120_08 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1RA_1LB0RF_0LB0RF_1RD0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1LA_1RB0LF_0RB0LF_1LD0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2120_09 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RG_1LE0RA_1RF0LE_0LB---_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LG_1RE0LA_1LF0RE_0RB---_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_2120_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LF_0RB---_1RA0RB_0RB1LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RF_0LB---_1LA0LB_0LB1RG_1RF1RC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;1;0] [0;1;0] [1;1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_2120_11 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0LD_1LE---_1LA0RA_0RG1RF_0RB1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [0;0;1] [0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2120_12 : ~halts (TM_from_str "1RB0LD_1LC---_1LE0RD_1RC1RD_1RG0LF_0LE1LF_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1RE0LD_1LC1LD_1LG0RF_0RE1RF_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2120_13 : ~halts (TM_from_str "1RB0LD_1RC---_1RD1LC_1RE0RD_0LF1RG_1LB1LE_1RD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2120_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_1LE1LC_1RC1RF_0RG0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_1RE1RC_1LC1LF_0LG0RA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2120_15 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_0LA1LC_0LF1RA_1RC0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_0RA1RC_0RF1LA_1LC0LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2120_16 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA---_0LA1LE_1LA0RG_0LD1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_0RA---_0RA1RE_1RA0LG_0RD1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2120_17 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD1LG_1LA1LB_1RF1LE_0LC0RF_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2120_18 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1LC_1LE1LA_1RF1LD_0RD0RF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2120_19 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RA1LD_0LE1LB_0LF---_1LA0RD_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2120_20 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0LD_0RB1RA_1LF---_1LA1LG_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=111 *)
Lemma bec7_2120_21 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB0RD_1LF1LE_0LD0LA_1RG1LE_---0RB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [1;0;1] [1;1;1] [1;0;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2120_22 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LF_1LB0LG_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2120_23 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD0RE_0LE---_1LA0RG_0LA1LF_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD0LE_0RE---_1RA0LG_0RA1RF_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2120_24 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RF0LD_1LE1LF_0RB---_1RA1LB_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
