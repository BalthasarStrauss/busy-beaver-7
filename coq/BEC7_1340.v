(* BEC7_1340.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1340) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1340_00 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LD0LC_0RE0LA_0RF1RD_1LA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RD0RC_0LE0RA_0LF1LD_1RA0LG_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1340_01 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD---_1LF1RE_0RD1RD_0LG0LE_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD---_1RF1LE_0LD1LD_0RG0RE_1LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1340_02 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1RG_1LF0RF_1LA0LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1340_03 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_1RB1LE_1LG0LF_1LA1LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1340_04 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RG_0RF1LE_0LD0LE_1RB---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LG_0LF1RE_0RD0RE_1LB---_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1340_05 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RD1LC_1RG1RA_0RF1RE_1LB1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RB_1LD1RC_1LG1LA_0LF1LE_1RB1LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1340_06 : ~halts (TM_from_str "1RB0RE_0LC0RB_0RD1LD_0LE1LD_1RA0LF_0RB1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1340_07 : ~halts (TM_from_str "1RB0RE_0LC1RC_1LD0RC_1LA1LD_1RD0LF_1LG0LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1340_08 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RD0RF_---1RG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LD0LF_---1LG_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1340_09 : ~halts (TM_from_str "1RB0RE_0RC0LF_0RD0RG_1LE1RC_1LF1RG_0LB---_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_0LD0LG_1RE1LC_1RF1LG_0RB---_0LE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1340_10 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RC_1RE1RG_1LF1RE_0LA0LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LC_1LE1LG_1RF1LE_0RA0RF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1340_11 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0RC_0LD1LE_1RF0RG_0LD1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0LC_0RD1RE_1LF0LG_0RD1LA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1340_12 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0LC_1RA1LC_0RF0RA_1LG0LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1340_13 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0LC_1RA1LC_0RF0RE_1LG0LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1340_14 : ~halts (TM_from_str "1RB0RE_1LC0RB_0RD1RC_1LE1RA_1LF0RG_1RC0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_0LD1LC_1RE1LA_1RF0LG_1LC0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1340_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_1RE0LA_0RF---_0RB1RG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_1LE0RA_0LF---_0LB1LG_0RB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1340_16 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LC_1RA0RF_1RG0LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA1RC_1LA0LF_1LG0RF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1340_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RB0RF_0RG1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LB0LF_0LG1LE_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1340_18 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LE1RF_1LC1RA_0RG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RE1LF_1RC1LA_0LG0LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1340_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD---_1RG0LA_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD---_1LG0RA_1RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1340_20 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RE1RG_1RA0RF_1RD---_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LE1LG_1LA0LF_1LD---_1RA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1340_21 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RE1LD_0LC1RF_0RA0LF_1LC1LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1340_22 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LF_0LA0RG_1LD1LF_1LC1LA_0RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1340_23 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LA1LD_1LA0LG_0RE0RA_---1RC_0RC0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1340_24 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RA_1LE1RF_0RC0LE_1RG0RD_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LA_1RE1LF_0LC0RE_1LG0LD_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
