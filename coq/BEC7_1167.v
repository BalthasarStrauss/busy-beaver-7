(* BEC7_1167.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1167) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1167_00 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RD0LC_0RE1RB_1LB1RA_1RD0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LD_1LD0RC_0LE1LB_1RB1LA_1LD0LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1167_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_---0RF_1RG0RA_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_1LG0LA_1LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1167_02 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RC_1LE1RA_0LC1LD_0LG0LA_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1167_03 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RC_1LE0LD_0RF0LD_0RB0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LC_1RE0RD_0LF0RD_0LB0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1167_04 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1RB_0RE0LD_1LC1RA_0RG---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD1LB_0LE0RD_1RC1LA_0LG---_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1167_05 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD---_1RE0LD_0LB0LF_1LG0RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD---_1LE0RD_0RB0RF_1RG0LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1167_06 : ~halts (TM_from_str "1RB1RF_1RC1LD_0RD0RD_1LA1RE_---1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_0LD0LD_1RA1LE_---1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1167_07 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD0LB_1RF1LE_1LD0LE_1RA0RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1167_08 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD0RB_0RE1RB_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1LD0LB_0LE1LB_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1167_09 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD0RE_1LB1RE_---1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD0LE_1RB1LE_---1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1167_10 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD0RF_1LE1RD_0LE1LA_0LB---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD0LF_1RE1LD_0RE1RA_0RB---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1167_11 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RE0RD_1LB1RD_1RF1LG_---0RG_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_1LE0LD_1RB1LD_1LF1RG_---0LG_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1167_12 : ~halts (TM_from_str "1RB1RG_0LC1LB_1LE1LD_0LB---_1RF1LB_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1167_13 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LC1LD_0LE0LD_1RF0RA_0RC---_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LE_1RC1RD_0RE0RD_1LF0LA_0LC---_1LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1167_14 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_0RE0LD_1LC1RF_0RE0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LC_0LE0RD_1RC1LF_0LE0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1167_15 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1RC_0LD1LA_0LA0RF_1LG---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1LC_0RD1RA_0RA0LF_1RG---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1167_16 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LD---_0RE0RC_1LF1RE_0LF1LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_0RD---_0LE0LC_1RF1LE_0RF1RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1167_17 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1RC_0RE---_0RF1LC_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA1LC_0LE---_0LF1RC_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1167_18 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RC_0LD1LA_0RF1RG_---1LB_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LC_0RD1RA_0LF1LG_---1RB_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1167_19 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RE0RD_1LB1RD_0LC1RF_0RG1LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RB_1LE0LD_1RB1LD_0RC1LF_0LG1RA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1167_20 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE1LD_1LC1RF_0RD0LE_0RB1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE1RD_1RC1LF_0LD0RE_0LB1LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1167_21 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD1LC_1RA0LC_1LD0RF_1RE1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD1RC_1LA0RC_1RD0LF_1LE1LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1167_22 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RA0LC_1LF0RE_---1RF_0LB1RA_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0LA0RC_1RF0LE_---1LF_0RB1LA_0LF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1167_23 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1RE1LC_0RF1RD_1RA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_1LE1RC_0LF1LD_1LA0LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1167_24 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE0LF_1RF0RF_0RA1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE0RF_1LF0LF_0LA1LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
