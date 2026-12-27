(* BEC7_1669.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1669) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1669_00 : ~halts (TM_from_str "1RB0RC_1LC0LA_1LD1RC_0LE0LD_1RF0RG_1RE---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RA_1RD1LC_0RE0RD_1LF0LG_1LE---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=01 d1=11 *)
Lemma bec7_1669_01 : ~halts (TM_from_str "1RB0RC_1LC1RF_---1LD_0LE0RB_1LA1LE_1RD0RG_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F B [0;1] [0;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1669_02 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD1LC_1RA0LE_0RG0RF_0LB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LE_1LD1RC_1LA0RE_0LG0LF_0RB0LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=00 d1=01 *)
Lemma bec7_1669_03 : ~halts (TM_from_str "1RB0RD_0RC---_0RD0RA_1RE0LF_1LF1RD_0RA0LG_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_0LD0LA_1LE0RF_1RF1LD_0LA0RG_1RE1RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D G F [0;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1669_04 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RA0LB_1LE---_1RF1LE_0LB0RF_1RD1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1669_05 : ~halts (TM_from_str "1RB0RD_1LC1RD_0RE1LA_---1RE_1LF0RC_0LF0LG_1RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LD_0LE1RA_---1LE_1RF0LC_0RF0RG_1LG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1669_06 : ~halts (TM_from_str "1RB0RD_1RC---_0LA1RF_1LE1RD_0LE1LC_0RA0RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_0RA1LF_1RE1LD_0RE1RC_0LA0LG_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1669_07 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LA0RG_0LE0LD_---1LC_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1669_08 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LA1RG_1RE1RD_1LB0RD_0LB1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RA1LG_1LE1LD_1RB0LD_0RB1RE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1669_09 : ~halts (TM_from_str "1RB0RD_1RC1LG_0LA0RC_0LE---_1LF0LA_1LG1LD_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1669_10 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RE0LC_1RA0RA_0RE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1669_11 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RD0RF_---1LG_0RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LD0LF_---1RG_0LG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1669_12 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RF0RF_1LG1RE_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LF0LF_1RG1LE_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1669_13 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_0LC1RG_1LF1RE_0LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_0RC1LG_1RF1LE_0RA0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1669_14 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LC_1RE0LC_1RA0RF_1LC1RG_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RC_1LE0RC_1LA0LF_1RC1LG_0LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1669_15 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_1LC0LF_1RC0RE_0RG0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1669_16 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_0LC1LB_0LF0RG_1RE1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE0RD_0RC1RB_0RF0LG_1LE1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1669_17 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD0LB_1RA0LC_0RA0RF_1RD1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C E F [1] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1669_18 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA1LC_1RB1RF_1LC0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LA1RC_1LB1LF_1RC0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1669_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RD0RF_1RG1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LD0LF_1LG1LE_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1669_20 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0LF_1LE1RE_1LC1RG_0RA0LC_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD0RF_1RE1LE_1RC1LG_0LA0RC_1LE1RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=001 *)
Lemma bec7_1669_21 : ~halts (TM_from_str "1RB0RE_1RC0LA_1LD1RA_1LE0LD_0LF0RG_1RG---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RA_1RD1LA_1RE0RD_0RF0LG_1LG---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D E [0] [1] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1669_22 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD---_1RB1LA_1LF1RE_1RC0LF_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD---_1LB1RA_1RF1LE_1LC0RF_0RD0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1669_23 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD1RC_1LE0LD_1RA0RG_1RE---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD1LC_1RE0RD_1LA0LG_1LE---_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1669_24 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RE0RD_1LA1RD_1LA---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LC_1LE0LD_1RA1LD_1RA---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
