(* BEC7_2083.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2083) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2083_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LF_1RF---_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2083_01 : ~halts (TM_from_str "1RB0RA_1RC0LC_0LD0LF_1LE1LB_0RC0LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_2083_02 : ~halts (TM_from_str "1RB0RA_1RC0LD_0RD1LE_1LE1RG_1LF0LD_1RA0LC_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2083_03 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD1LF_1LE1RD_0LA0LC_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2083_04 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_1LG0LE_0RC0LF_1RD---_1LB0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2083_05 : ~halts (TM_from_str "1RB0RA_1RC1RC_0LD0RG_0LB0LE_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=011 *)
Lemma bec7_2083_06 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LD_1LE0LC_0LF1LC_1RE1RA_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=011 *)
Lemma bec7_2083_07 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD1LA_1LE0LF_0LA1LF_1RD0LD_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2083_08 : ~halts (TM_from_str "1RB0RB_0RC1RE_1LD1LF_1LE1LG_1RA0LD_0RA---_1LE1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_2083_09 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_1LB1RE_---1RF_1LA0RG_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0LD0RC_1RB1LE_---1LF_1RA0LG_0LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2083_10 : ~halts (TM_from_str "1RB0RB_1LC1RG_0RD0LC_0LB1RE_1RF---_1LA0RC_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_0LD0RC_0RB1LE_1LF---_1RA0LC_1LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_2083_11 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0RE_1RE1RD_1LF1RA_0RD1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_1LD0LE_1LE1LD_1RF1LA_0LD1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G F [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2083_12 : ~halts (TM_from_str "1RB0RC_1LA0RF_1LD1RC_0RE0LD_0LC0RB_1RC0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_1RD1LC_0LE0RD_0RC0LB_1LC0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2083_13 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RD1RC_1LE1RD_0LF0LE_1RA1LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_0LD1LC_1RE1LD_0RF0RE_1LA1RF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2083_14 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF0RG_---0RG_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF0LG_---0LG_1RD1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2083_15 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF0RG_0LA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF0LG_0RA1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2083_16 : ~halts (TM_from_str "1RB0RC_1LB1LC_0LD1RG_1LE1LD_1RF0LE_0RF0RA_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2083_17 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_0RE1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_0LE1LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2083_18 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD1LD_0RE0LC_1LD1RA_1RD0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_0RD1RD_0LE0RC_1RD1LA_1LD0LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2083_19 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LG1LD_0LE1LB_1LA1LE_0RB1RA_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2083_20 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1LC_1RE0LC_0RF1RA_1LD0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_0RD1RC_1LE0RC_0LF1LA_1RD0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2083_21 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RA1LC_0RE1RD_1LF1RE_0LC0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1LA1RC_0LE1LD_1RF1LE_0RC0RF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2083_22 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LC_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1LD0RC_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_2083_23 : ~halts (TM_from_str "1RB0RD_0RC1LE_1RD0LG_1LE1RC_1RF0LE_1LB0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RE_1LD0RG_1RE1LC_1LF0RE_1RB0LA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2083_24 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RD_1LE1RF_1RB0LE_0LA0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LD_1RE1LF_1LB0RE_0RA0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.
