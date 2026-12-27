(* BEC7_1934.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1934) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1934_00 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1RC_0RE0LD_1LF0RA_0LC1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1LC_0LE0RD_1RF0LA_0RC1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1934_01 : ~halts (TM_from_str "1RB1RA_0LC0RC_1LD1LB_1RE---_0LF1LE_1RG0LE_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1934_02 : ~halts (TM_from_str "1RB1RA_0RC0RD_1LD0RC_0LD0LE_1RF1LE_1LE1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LD_1RD0LC_0RD0RE_1LF1RE_1RE1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1934_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1RG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1LG1LA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1934_04 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0LE1LF_1RE0RA_---1LG_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0RE1RF_1LE0LA_---1RG_1RD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1934_05 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LD0RF_1RG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RD0LF_1LG1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1934_06 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LF1RG_---1RA_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RF1LG_---1LA_1RA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1934_07 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG0RC_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1934_08 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0RD_0RA1LE_1LF1RG_1RB0LF_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---0LD_0LA1RE_1RF1LG_1LB0RF_1RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1934_09 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RA1RF_0LG0RC_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_0RG0LC_1LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1934_10 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RA1RF_1LA0RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1RA0LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1934_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RA1RF_1RG0RC_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1LG0LC_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1934_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RG1RF_1RA0RC_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LG1LF_1LA0LC_1LF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1934_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG1RF_0LB---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG1LF_0RB---_1LB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1934_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG1RF_0LB---_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG1LF_0RB---_1LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1934_15 : ~halts (TM_from_str "1RB1RA_1LC1LG_---1LD_1LE0LD_1RF1LB_0RA1RE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RG_---1RD_1RE0RD_1LF1RB_0LA1LE_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1934_16 : ~halts (TM_from_str "1RB1RA_1LC1RF_0RA1LD_0RE0LD_0LB1RE_1RG0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_0LA1RD_0LE0RD_0RB1LE_1LG0LB_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1934_17 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0RB_1RA0LE_0LD1LC_1RC0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD0LB_1LA0RE_0RD1RC_1LC0LG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1934_18 : ~halts (TM_from_str "1RB1RB_0RC---_1LD1RF_0LD1LE_1RA1RG_0RD1RC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC---_1RD1LF_0RD1RE_1LA1LG_0LD1LC_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1934_19 : ~halts (TM_from_str "1RB1RB_1LC0RD_1LF1LA_---1RE_1RC0RE_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LD_1RF1RA_---1LE_1LC0LE_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1934_20 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD1LC_0LE0RD_1RC1LB_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1934_21 : ~halts (TM_from_str "1RB1RC_0LA0RF_0RD0LC_1LE1RB_1LC1RE_1RE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LF_0LD0RC_1RE1LB_1RC1LE_1LE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1934_22 : ~halts (TM_from_str "1RB1RC_0LC0RB_1RE1LD_1RA0LF_1RB1LE_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1934_23 : ~halts (TM_from_str "1RB1RC_0RC0LE_1RD0RC_1LE1LA_1LG0LF_1LD---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1934_24 : ~halts (TM_from_str "1RB1RC_1LA---_1LD1RC_1LE0LD_0RF1RA_0RG1RE_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.
