(* BEC7_1844.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1844) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1844_00 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1844_01 : ~halts (TM_from_str "1RB1RA_1LC1LB_0LE0LD_1LB1LG_1RF0LE_0RF0RA_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1844_02 : ~halts (TM_from_str "1RB1RA_1LC1LE_---1LD_1RB0LD_1LA1RF_---0RG_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_---1RD_1LB0RD_1RA1LF_---0LG_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1844_03 : ~halts (TM_from_str "1RB1RA_1LC1RF_0RA1LD_0RE0LD_0LB0LC_1RG0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_0LA1RD_0LE0RD_0RB0RC_1LG0LB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1844_04 : ~halts (TM_from_str "1RB1RA_1RC1RA_0LD---_1RE1RD_1LF0RD_1RA0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_0RD---_1LE1LD_1RF0LD_1LA0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1844_05 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0LD_1RE1LC_0LF0RE_1RD1LA_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1844_06 : ~halts (TM_from_str "1RB1RB_0RC0LE_1LD1RA_1LB0RG_0LB1LF_0RG---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RE_1RD1LA_1RB0LG_0RB1RF_0LG---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1844_07 : ~halts (TM_from_str "1RB1RB_0RC1RD_0RD---_0RE1RA_1LF0RD_0LF0LG_1RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LD_0LD---_0LE1LA_1RF0LD_0RF0RG_1LG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1844_08 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RB_1RF0LE_0LD1LC_---1LA_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD0LB_1LF0RE_0RD1RC_---1RA_0RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1844_09 : ~halts (TM_from_str "1RB1RC_0LC0RC_1RD1LB_1RE1RG_---1LF_1LC0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1844_10 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RC_1LE1RD_0LF0LE_1RG1LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1844_11 : ~halts (TM_from_str "1RB1RC_1LA---_0RE0RD_1RE1LC_1LF1RD_0RG0LF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_0LE0LD_1LE1RC_1RF1LD_0LG0RF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1844_12 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RF1RD_0RB---_0RC0LD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LE_0LF1LD_0LB---_0LC0RD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1844_13 : ~halts (TM_from_str "1RB1RC_1LA1RA_---1LD_0LD1LE_1RE1RF_0RA1LG_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LA_---1RD_0RD1RE_1LE1LF_0LA1RG_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1844_14 : ~halts (TM_from_str "1RB1RC_1LC---_1RD0RA_1LE1RG_1LF1RE_0RD0LF_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LD0LA_1RE1LG_1RF1LE_0LD0RF_0RF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1844_15 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LG0LD_1RE1LC_1LF---_1RB1LE_1RA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1844_16 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB---_1RF0RA_1LG1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_1RB---_1LF0LA_1RG1LE_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1844_17 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LD_0RE1RG_1RF---_0LD1RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RD_0LE1LG_1LF---_0RD1LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1844_18 : ~halts (TM_from_str "1RB1RD_0LC0LB_0RE1RD_1LB1RD_1RC0RF_1RG---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RB_0LE1LD_1RB1LD_1LC0LF_1LG---_1RA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1844_19 : ~halts (TM_from_str "1RB1RD_0RC---_0LD0RD_1LE0RA_1LF1RE_0RG0LF_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0RD0LD_1RE0LA_1RF1LE_0LG0RF_1RE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1844_20 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LG1RA_1LE1RB_---0LA_0RB1RF_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0RG1LA_1RE1LB_---0RA_0LB1LF_0RC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1844_21 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RF0LD_0RE0LC_1RA0RB_0LA---_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LG_0LF0RD_0LE0RC_1LA0LB_0RA---_1LB1RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1844_22 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RF0LD_0RE0LC_1RA0RB_0LG---_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LG_0LF0RD_0LE0RC_1LA0LB_0RG---_1LB1RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1844_23 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RG_1LA1LD_1LB1LF_1LB---_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1844_24 : ~halts (TM_from_str "1RB1RD_1RC0RD_0RD---_1LE1RD_1RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LD_0LD---_1RE1LD_1LA1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
