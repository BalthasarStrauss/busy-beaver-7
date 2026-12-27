(* BEC7_645.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 645) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_645_00 : ~halts (TM_from_str "1RB---_0LC0LD_1RE1LD_0LB0RF_0LE1LF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_645_01 : ~halts (TM_from_str "1RB---_0LC0LE_1RD1LB_0RD1RA_0LF1LF_1LB0LG_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_645_02 : ~halts (TM_from_str "1RB---_0LC0LG_1LF1LD_0RE0LB_1RA0RE_0RB0LC_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_645_03 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_1LA0LF_1RB1LE_1RE0LG_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_645_04 : ~halts (TM_from_str "1RB---_0LC1LB_1LF0LD_1LE1RD_1LA0LB_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_645_05 : ~halts (TM_from_str "1RB---_0LC1LB_1RE0LD_1LA0LG_1RF0RC_0RA0RF_0RD1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_645_06 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RD_0RE1RD_1LF0RG_1LB---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LD_0LE1LD_1RF0LG_1RB---_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_645_07 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RB_1RE0LG_1LF1RE_1LA0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LB_1LE0RG_1RF1LE_1RA0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F A [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_645_08 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RD_1LE0LG_1RF0LD_1LE1RA_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LD_1RE0RG_1LF0RD_1RE1LA_0RE1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_645_09 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD0LE_1RA1LF_0RG0LE_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD0RE_1LA1RF_0LG0RE_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_645_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0LE_1LE0RF_0RD0LC_1RG0LG_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0RE_1RE0LF_0LD0RC_1LG0RG_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_645_11 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LC_1RE0RD_1LF0RE_0LG1LG_1LG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_645_12 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_0LB0RE_1RC1LF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G A [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_645_13 : ~halts (TM_from_str "1RB---_1LC0LE_1LD1RC_1LE0LD_0RF0RG_0RA1RF_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1RD1LC_1RE0RD_0LF0LG_0LA1LF_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_645_14 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RE1LD_1RF0RE_0LG0RE_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_645_15 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LB_1RF0RE_1RC0RD_1LC0LF_0RD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_645_16 : ~halts (TM_from_str "1RB---_1LC0RA_0RF1RD_0RB1RE_1LF1RE_1LG0LF_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LF1LD_0LB1LE_1RF1LE_1RG0RF_0LC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_645_17 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1LE1LG_1RF0LE_0RF1RA_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1RE1RG_1LF0RE_0LF1LA_0RG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_645_18 : ~halts (TM_from_str "1RB---_1LC0RE_0LC0LD_1RD1RB_0RB1RF_0RA1RG_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RC0RD_1LD1LB_0LB1LF_0LA1LG_0LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_645_19 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC1RD_0RB0LF_0LE0LE_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC1LD_0LB0RF_0RE0RE_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_645_20 : ~halts (TM_from_str "1RB---_1LC1LE_1LD0LC_1LA0LC_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_645_21 : ~halts (TM_from_str "1RB---_1LC1LE_1RG0LD_1LA0RC_0LB0LF_1LE1LD_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1LG0RD_1RA0LC_0RB0RF_1RE1RD_0LD0LG")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C D (@nil Sym) (@nil Sym) [1;0;1] [0;0;1] [0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_645_22 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0LG_0RF0RB_1LD1RF_1RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0RG_0LF0LB_1RD1LF_1LG0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_645_23 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE1LD_0RG0RF_1LF0RG_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE1RD_0LG0LF_1RF0LG_1LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_645_24 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE1RG_1RA0RF_1RD0RF_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE1LG_1LA0LF_1LD0LF_1RE1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
