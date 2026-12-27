(* BEC7_1021.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1021) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1021_00 : ~halts (TM_from_str "1RB0LC_1LC1RA_---1LD_1RD1RE_1LF0RE_0LF1RG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_---1RD_1LD1LE_1RF0LE_0RF1LG_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1021_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_0RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1021_02 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1RC_1LE0RG_1LF1LE_1RD0LF_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_0LD1LC_1RE0LG_1RF1RE_1LD0RF_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1021_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0RA_1LE1RD_0RF0LE_0LD1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0LA_1RE1LD_0LF0RE_0RD1RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1021_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LC1RD_1LB0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LF_1RC1LD_1RB0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1021_05 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1LF_1LE0LD_0LF0LA_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1021_06 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD1LG_0LE0RD_0RC1LF_1LA---_1LC1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1021_07 : ~halts (TM_from_str "1RB0LD_1LC1RA_1LA1LC_1LF0RE_0LC---_1RG1LD_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1021_08 : ~halts (TM_from_str "1RB0LD_1LC1RC_---0RA_0RE1LG_1RF1RE_1LD0RC_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_---0LA_0LE1RG_1LF1LE_1RD0LC_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1021_09 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA0RC_0LF1LE_1LF0LG_1LA1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1021_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LF1LC_0LA1LF_1RG0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RF1RC_0RA1RF_1LG0RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1021_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_0LG0RF_1LG---_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_0RG0LF_1RG---_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1021_12 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD0RC_1RB1LE_1LA1LF_0LB---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=01 d1=10 *)
Lemma bec7_1021_13 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD1RE_0LA1LD_1RG0RF_0RG---_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_0RD1LE_0RA1RD_1LG0LF_0LG---_0LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [0;1] [0;0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1021_14 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RB_0LE0RE_0LF0LD_1LC---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA0LB_0RE0LE_0RF0RD_1RC---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1021_15 : ~halts (TM_from_str "1RB0LE_0RC0LE_0RD1RC_1LA0RG_0LB1LF_1LB---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RE_0LD1LC_1RA0LG_0RB1RF_1RB---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1021_16 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1LG0LF_1LE---_0RG1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1021_17 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_1LD1RA_0LA1LF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA---_1RD1LA_0RA1RF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1021_18 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RB_0LE0LD_1RE0RF_1RC1RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LB_0RE0RD_1LE0LF_1LC1LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1021_19 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_1RF1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1021_20 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0LG0RE_1LF0LB_1LA0RA_0RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1021_21 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB0RE_1RF1LG_1LG---_1LA1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1021_22 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LF_1LA0RC_0LA1LD_0RB---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RF_1RA0LC_0RA1RD_0LB---_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1021_23 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RC_1LA0RC_0LA1LF_1LA0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LC_1RA0LC_0RA1RF_1RA0LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1021_24 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RC_1LA0RC_0LF1LD_---1RG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LC_1RA0LC_0RF1RD_---1LG_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
