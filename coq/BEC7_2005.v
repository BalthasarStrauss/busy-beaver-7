(* BEC7_2005.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2005) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2005_00 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD0LC_1LG0LE_---1LF_0RB1LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2005_01 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LB1RF_1LG1LE_1LB---_1RA0RB_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2005_02 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD1LG_1RB0LE_0LF1LC_1LB0RD_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2005_03 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_1LG0LE_0RC0LF_1RE---_1LB0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2005_04 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_0LD0LE_1LF1LE_1RB0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2005_05 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB0RG_1RG0LE_1LB0LF_1LD1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2005_06 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_0LB1RE_1RF1RF_1LA0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0LD0RC_0RB1LE_1LF1LF_1RA0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2005_07 : ~halts (TM_from_str "1RB0RB_1RC1LB_0LD0RC_0RB1LE_0LF1RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2005_08 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD1LF_0LE1LA_1RA1LC_1LD0LG_---0LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2005_09 : ~halts (TM_from_str "1RB0RC_0LC0RB_1LD1RC_1RG0RE_1LF1RE_0LD0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LB_1RD1LC_1LG0LE_1RF1LE_0RD0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2005_10 : ~halts (TM_from_str "1RB0RC_0RC---_1LD1RA_1LE1RG_1LF1RE_0RD0LF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_1RD1LA_1RE1LG_1RF1LE_0LD0RF_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2005_11 : ~halts (TM_from_str "1RB0RC_0RC0RA_1LD0RC_0LD1LE_0LF0LD_1LA1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LA_1RD0LC_0RD1RE_0RF0RD_1RA1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2005_12 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1RF_0LG1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1LF_0RG1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2005_13 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_1LE1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_1RE1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2005_14 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LB0LD_1RA0RF_1RA1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RB0RD_1LA0LF_1LA1LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2005_15 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0RB_1LE1RC_0LF0LE_1RG1RD_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1LD0LB_1RE1LC_0RF0RE_1LG1LD_0LF1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2005_16 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_---1LC_1LG0RC_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2005_17 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_0LG0LE_0LG1LF_1LD---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_2005_18 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1RA0LE_1RF0LC_1RG0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LF_1LD1RC_1LA0RE_1LF0RC_1LG0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;0] [0;0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2005_19 : ~halts (TM_from_str "1RB0RD_0RC1RB_0LD1RE_0RE0RG_1LF1RA_1LG---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_0RD1LE_0LE0LG_1RF1LA_1RG---_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2005_20 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RF_1RB0LF_1RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LF_1LB0RF_1LB0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2005_21 : ~halts (TM_from_str "1RB0RD_1LC0LD_0RD0LC_1LB1RE_1RA1RF_0RA1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RD_0LD0RC_1RB1LE_1LA1LF_0LA1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2005_22 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RF0LD_0LE1LB_1RA0LD_1LA1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LF0RD_0RE1RB_1LA0RD_1RA1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2005_23 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RD0LC_0LB1RE_0RF---_1RG0RF_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0LD0RC_0RB1LE_0LF---_1LG0LF_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2005_24 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LD0LC_1RE0RB_0LD1RF_1RG1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RD0RC_1LE0LB_0RD1LF_1LG1LE_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.
