(* BEC7_2097.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2097) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2097_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RD_0RF1RG_1LC1RF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LD_0LF1LG_1RC1LF_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2097_01 : ~halts (TM_from_str "1RB---_0LC0LE_0RD1RC_1LE1RD_0LF0LE_1RG1LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2097_02 : ~halts (TM_from_str "1RB---_0LC0RA_0RE1RD_1RC0LG_1LF0RE_0LF1LC_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_0LE1LD_1LC0RG_1RF0LE_0RF1RC_0LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2097_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LF1LD_1RC0LE_0LD0LA_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2097_04 : ~halts (TM_from_str "1RB---_0LC1LE_1RF0LD_1LE0LF_0RD1LB_1RG0LB_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2097_05 : ~halts (TM_from_str "1RB---_0LC1LF_1RB1LD_1LE0LA_1RF0LD_1RG0LF_0RG1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2097_06 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RE_1LE1RC_0RG0LF_1LE0LF_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LE_1RE1LC_0LG0RF_1RE0RF_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_2097_07 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RA_0RE1RD_0RF1RD_1LA1RA_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LA_0LE1LD_0LF1LD_1RA1LA_0RB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2097_08 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LG_0LE1LD_1RA1LF_0LG0RC_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2097_09 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RA_1RE0RF_1LF1RD_0LG0LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LA_1LE0LF_1RF1LD_0RG0RF_0LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2097_10 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD0LE_1LF0RG_0RG1RB_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD0RE_1RF0LG_0LG1LB_0RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_2097_11 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0RA_1LE1RB_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1LD0LA_1RE1LB_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=11 *)
Lemma bec7_2097_12 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0RB_0LE1LC_1RE0LF_1LE0LG_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B D [0;0] [1;0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2097_13 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RF_0LD1LE_1RF0LG_0RC1RF_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LF_0RD1RE_1LF0RG_0LC1LF_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2097_14 : ~halts (TM_from_str "1RB---_1LC0LA_1RD0LC_0RD0RE_0RF0LB_1LF0LG_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2097_15 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LC_1RE0RD_1LF0RE_0LG0RF_1LG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2097_16 : ~halts (TM_from_str "1RB---_1LC0LD_0RD1LA_1LE1LD_1RF0LE_0RF0RG_1LB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2097_17 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LA_0LB1LB_1RF1LE_0LG0RF_0RE1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_2097_18 : ~halts (TM_from_str "1RB---_1LC0RA_0RB1LD_1RC1RE_1LF1RE_0LG0LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LB1RD_1LC1LE_1RF1LE_0RG0RF_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2097_19 : ~halts (TM_from_str "1RB---_1LC0RA_0RE1RD_1LE1RD_1LF0LE_0RG1LC_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LE1LD_1RE1LD_1RF0RE_0LG1RC_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2097_20 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0RE0LD_0LC1RF_1LE0RG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0LE0RD_0RC1LF_1RE0LG_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2097_21 : ~halts (TM_from_str "1RB---_1LC0RA_1RG1RD_1LE0RD_0LE0LF_0RB0LC_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LG1LD_1RE0LD_0RE0RF_0LB0RC_1LF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2097_22 : ~halts (TM_from_str "1RB---_1LC0RF_0RF1LD_1LE1RD_1LC0LE_1RA0RG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LF1RD_1RE1LD_1RC0RE_1LA0LG_1RA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2097_23 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LB1RG_0RB0LF_0LE1RA_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_0RB1LG_0LB0RF_0RE1LA_1LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2097_24 : ~halts (TM_from_str "1RB---_1LC0RF_1LG1LD_0LE0RD_1LA1LC_1RD1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
