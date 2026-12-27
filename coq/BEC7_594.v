(* BEC7_594.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 594) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_594_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RD_---1LE_1LF0LF_0RF1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_594_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RD_0LF1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_594_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RE_0LA0LE_1RD0RF_1RC---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_594_03 : ~halts (TM_from_str "1RB1LG_1RC1LB_1RD0RC_0RE0LE_0LF0RB_1LA---_0LD1LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=1 *)
Lemma bec7_594_04 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD1RF_1RE0LD_0RE1LA_0LA0RB_---1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_594_05 : ~halts (TM_from_str "1RB1RA_0RC---_1RD1RC_1LE0RC_1RG0LF_0LE1LF_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1LD1LC_1RE0LC_1LG0RF_0RE1RF_0LD1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_594_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RF1RG_1LC---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LF1LG_1RC---_0RD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_594_07 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RF0LE_1RG0LG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LF0RE_1LG0RG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_594_08 : ~halts (TM_from_str "1RB1RA_1LC1LG_---1LD_1LE0LD_1RF1LB_0RA1RE_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RG_---1RD_1RE0RD_1LF1RB_0LA1LE_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_594_09 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RG1LD_1LE0LD_0RB1LF_---1LG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_1LG1RD_1RE0RD_0LB1RF_---1RG_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0101 *)
Lemma bec7_594_10 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LC0LA_1LE0RB_---0LF_1LG0LB_1RE1LD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F B (@nil Sym) (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_594_11 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD1RC_1LE0RC_1RA0LF_0LE1LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_594_12 : ~halts (TM_from_str "1RB1RB_0RC---_1RD0RA_1RE1RD_1LF0RD_0RC0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC---_1LD0LA_1LE1LD_1RF0LD_0LC0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_594_13 : ~halts (TM_from_str "1RB1RB_1LB1LC_0LD1LE_1RA1LD_1RG0LF_0LE---_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_594_14 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RF_1LE1RD_0RC0LE_0RG0RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LF_1RE1LD_0LC0RE_0LG0LB_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_594_15 : ~halts (TM_from_str "1RB1RB_1RC0RA_1RD---_1LE1RG_1LF1RE_0RD0LF_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1LD---_1RE1LG_1RF1LE_0LD0RF_0LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_594_16 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RA_1LE1RG_1LF1RE_0RD0LF_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD0LA_1RE1LG_1RF1LE_0LD0RF_0RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_594_17 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0RC_1RE---_1LF1RE_0LG0LF_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_0LD0LC_1LE---_1RF1LE_0RG0RF_1RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_594_18 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1LF_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1RF_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_594_19 : ~halts (TM_from_str "1RB1RC_1LC---_0LC0RD_1LE0RE_1RF0LE_0RG1RF_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_0RC0LD_1RE0LE_1LF0RE_0LG1LF_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_594_20 : ~halts (TM_from_str "1RB1RC_1LC0LB_0RA0RD_0RF1RE_0RD---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RB_0LA0LD_0LF1LE_0LD---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_594_21 : ~halts (TM_from_str "1RB1RC_1RC1LC_1RD0LG_1LE0RF_---0LF_0RD0LA_1LC1LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_594_22 : ~halts (TM_from_str "1RB1RC_1RC1RE_0RD1RG_1LA1RD_1LF0RE_0LF0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LE_0LD1LG_1RA1LD_1RF0LE_0RF0RB_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_594_23 : ~halts (TM_from_str "1RB1RD_0LC---_1RD1LC_1RA0LE_0LF1LF_1RG0LE_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_594_24 : ~halts (TM_from_str "1RB1RD_0RC0LB_0LD1RE_1LB1RD_0RF---_1LD0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RB_0RD1LE_1RB1LD_0LF---_1RD0LG_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.
