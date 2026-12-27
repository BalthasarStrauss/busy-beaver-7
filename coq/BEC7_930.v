(* BEC7_930.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 930) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_930_00 : ~halts (TM_from_str "1RB0LB_0LC1RE_1LD1LC_1RB1LG_0LF0RE_0RA0LD_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_930_01 : ~halts (TM_from_str "1RB0LB_0RC1RA_1LD1RD_1LE1RF_1RB0LE_1LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LA_1RD1LD_1RE1LF_1LB0RE_1RB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_930_02 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_0LB0RF_1RA1LF_---1LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_930_03 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LE1RD_1LF0RC_1LA---_1RG0LF_0RG1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_930_04 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LA1LB_1LE0LG_1RF1LD_0RB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_930_05 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LD0RC_0RB1LE_0LF1RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=11 *)
Lemma bec7_930_06 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0RG_0LF1LE_1LA1LD_0LB---_0LA0RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat E G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_930_07 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA---_1LE1LD_1RF1LE_1RG0RF_0LG1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_930_08 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LA1LD_1LA0RE_1RD1RF_1RD0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_0RA1RD_1RA0LE_1LD1LF_1LD0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_930_09 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RF_1LE0RE_1RB0LE_0RD1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD1LF_1RE0LE_1LB0RE_0LD1LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_930_10 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RA_1RE1RD_1LF0RD_0RA0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LA_1LE1LD_1RF0LD_0LA0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_930_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RA1LC_1LA0LE_1RC1LA_0RB1RG_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_930_12 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_1LE1LD_1RF0LE_0RF0RB_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_930_13 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA0RC_0LF1LE_1LF0LB_1LA1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_930_14 : ~halts (TM_from_str "1RB0LD_1RC1LE_0LA0LA_1LA0LB_1LC1RF_1RA0RG_0RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_930_15 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1LF_0RG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1RF_0LG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_930_16 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_0LE0RD_1LC0LD_1RC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LB_0RE0LD_1RC0RD_1LC1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_930_17 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RE1LD_0LC1LA_1RF0LG_1LB0RF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_930_18 : ~halts (TM_from_str "1RB0LE_0LC1RA_---1LD_1LE1LC_1LF1LA_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_930_19 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LF_1LA1LE_1RC1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_930_20 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LB_1LA1RC_1LD0LE_0RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RB_1RA1LC_1RD0RE_0LG1LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_930_21 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LA0RA_1RB0LA_---1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RA0LA_1LB0RA_---1LG_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_930_22 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_0RA---_1LF1LA_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_930_23 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RD0LC_0LA1RF_0RB1LA_0RA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1LD0RC_0RA1LF_0LB1RA_0LA0LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_930_24 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1RC_1LE0RC_1RB0LF_1LG1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1LC_1RE0LC_1LB0RF_1RG1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
