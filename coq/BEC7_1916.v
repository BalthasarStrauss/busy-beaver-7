(* BEC7_1916.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1916) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1916_00 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LC_0RF1RE_1RA1RF_1RF1RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0RC_0LF1LE_1LA1LF_1LF1LG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1916_01 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB0RF_1RC1LF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1916_02 : ~halts (TM_from_str "1RB---_0LC0RA_0LE1RD_1LE1RG_0RD1RF_1LG1RF_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_0RE1LD_1RE1LG_0LD1LF_1RG1LF_0LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1916_03 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0LD_1LB0RA_1LF1LE_1RB0LE_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1916_04 : ~halts (TM_from_str "1RB---_0LC1RB_1RF0RD_1LE1RD_1LC0LE_1RA1RG_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1LF0LD_1RE1LD_1RC0RE_1LA1LG_0LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1916_05 : ~halts (TM_from_str "1RB---_0LC1RD_0LD0LD_1RA1RE_1LF0RG_0LF1LC_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_0RD0RD_1LA1LE_1RF0LG_0RF1RC_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1916_06 : ~halts (TM_from_str "1RB---_0LC1RD_1LE0RD_1RC0RA_0RG1LF_1LE0LF_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1RE0LD_1LC0LA_0LG1RF_1RE0RF_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1916_07 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RF_0RE1RD_1LF0RG_1LB1RD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LF_0LE1LD_1RF0LG_1RB1LD_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1916_08 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0RG_1LD1LA_1RF1LE_1RG0RF_1LC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1916_09 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RG_1RE0LB_1LB0RD_0LB1LE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LG_1LE0RB_1RB0LD_0RB1RE_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1916_10 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LD_1RE0LG_1RF1LE_1LB0RF_1LC1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1916_11 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RB_0LD0LE_1LF0LF_1RG1RC_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LB_0RD0RE_1RF0RF_1LG1LC_1LF1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1916_12 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RC_1LE1RC_1LF0LE_0RB1LG_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1LD0LC_1RE1LC_1RF0RE_0LB1RG_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1916_13 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RF_0LD0LE_1RA1RC_0RC1RF_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LF_0RD0RE_1LA1LC_0LC1LF_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1916_14 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LC_0RD0RE_1LF1LC_0LG0LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1916_15 : ~halts (TM_from_str "1RB---_1LC0LA_0RC1RD_1LE0RD_0LF1LB_1LF1LG_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1916_16 : ~halts (TM_from_str "1RB---_1LC0LB_0LD0LC_0RE1RF_1RD1RA_1RF0RG_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0RD0RC_0LE1LF_1LD1LA_1LF0LG_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1916_17 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB0RG_1RF0LE_0RF0RA_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1916_18 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1RB_0RF1RG_1LD1RF_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1LB_0LF1LG_1RD1LF_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1916_19 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_0RE0LD_0LF1RF_0RB1RF_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_0LE0RD_0RF1LF_0LB1LF_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1916_20 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC1RD_0RB0LF_0LE0LE_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC1LD_0LB0RF_0RE0RE_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1916_21 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LG1LA_1RB0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1916_22 : ~halts (TM_from_str "1RB---_1LC1LE_1RD1LC_1RE0RD_0LB0LF_0LG0RC_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1916_23 : ~halts (TM_from_str "1RB---_1LC1LG_1LD0LB_1RE1LD_1RF0RE_0LG0RE_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1916_24 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE1LD_0RB1RF_1RG0RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE1RD_0LB1LF_1LG0LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
