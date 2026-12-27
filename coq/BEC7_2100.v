(* BEC7_2100.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2100) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2100_00 : ~halts (TM_from_str "1RB0LC_0LC1RE_---0LD_1LE0RD_0LF1LE_1RG1LG_1RD1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2100_01 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1RC_1LE1LF_0LA1LD_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_2100_02 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD0RD_1LE0RG_1RF1LC_1RC0RF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2100_03 : ~halts (TM_from_str "1RB0LC_1LA1RA_0RD0LA_1RE0RF_1RB1RC_1LE1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LA_0LD0RA_1LE0LF_1LB1LC_1RE1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2100_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1LA1LD_0LA0RF_1RF0RE_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2100_05 : ~halts (TM_from_str "1RB0LC_1LB1LA_1RD0LG_1RE1LD_1RF0RE_0LB0LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2100_06 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RF0LD_1LE0RC_1LB1RA_0RA0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LF0RD_1RE0LC_1RB1LA_0LA0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_2100_07 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LG1LD_0RB1RE_0RF0RE_1LD---_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0RG1RD_0LB1LE_0LF0LE_1RD---_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2100_08 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RE0RB_0RB1RG_1LF0RE_0LF0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1LE0LB_0LB1LG_1RF0LE_0RF0RA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2100_09 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1RA_1RE0RE_1LF0RD_0RA0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1LD1LA_1LE0LE_1RF0LD_0LA0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G F [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2100_10 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD0RE_1LE1RD_0LF0LE_0RA1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD0LE_1RE1LD_0RF0RE_0LA1RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2100_11 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE0LD_1LB---_1RF1LE_1LA0RF_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2100_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1RD_1LA1LD_0RB1RE_0LG0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2100_13 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA0RC_0LF1LE_1LF1LG_1LA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2100_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD1LF_1LA0LE_0RB0LC_1LG0LD_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2100_15 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD---_1LA1LE_1LA1RF_1LD1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2100_16 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LD1LF_1LA1LE_---0LC_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2100_17 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RB_0LA1LE_1LF1LE_1RG0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LB_0RA1RE_1RF1RE_1LG0RG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2100_18 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA---_0LA1LE_1LA0RG_0LG1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA---_0RA1RE_1RA0LG_0RG1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2100_19 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB1LG_1LA0RB_0RB1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2100_20 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RE1LD_0LB1LA_1RF0LF_1LB0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2100_21 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD1LC_0LE0RD_0RA0LF_1LG---_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2100_22 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0RA_1RE0RG_1LB0RD_0LB1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0LA_1LE0LG_1RB0LD_0RB1RE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2100_23 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD---_1RA1LC_1LA0LF_1LE0LD_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2100_24 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1LC_0LB0RD_0LF1LF_1LC1LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.
