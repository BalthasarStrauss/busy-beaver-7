(* BEC7_1178.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1178) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1178_00 : ~halts (TM_from_str "1RB0RF_1RC1RC_0RD1RF_1RE---_0LC1RD_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LC_0LD1LF_1LE---_0RC1LD_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1178_01 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LB0RD_---0RE_1RF1LA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LD_1RB0LD_---0LE_1LF1RA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1178_02 : ~halts (TM_from_str "1RB0RF_1RC1RF_1RD1RF_1LE1RD_1LA0LE_0RA0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1LD1LF_1RE1LD_1RA0RE_0LA0RG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1178_03 : ~halts (TM_from_str "1RB0RG_0LB1RC_1LD1RC_1LE0LD_0RE1RF_0RA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1LC_1RD1LC_1RE0RD_0LE1LF_0LA0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1178_04 : ~halts (TM_from_str "1RB0RG_0LC1LC_1LE1LD_1LC1LB_1RF0LE_0RF0RA_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F A [1] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1178_05 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LD1RC_0RE0LD_0LC1RF_0RA1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RE_1RD1LC_0LE0RD_0RC1LF_0LA1LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1178_06 : ~halts (TM_from_str "1RB0RG_0LC1RE_1RB1LD_1LC0LF_0RE0RA_1LD0LD_1RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1178_07 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RD1LC_1LF1LE_---0LF_1RA0LD_0RA1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1178_08 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD0RF_1LE1RB_1RC0LE_1LA---_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD0LF_1RE1LB_1LC0RE_1RA---_1LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1178_09 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RC_0LE0LD_1RF1LE_---1RA_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1LC_0RE0RD_1LF1RE_---1LA_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1178_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RC_1LE0LD_1RB0LD_1RA0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LC_1RE0RD_1LB0RD_1LA0RB_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1178_11 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LD1RC_0RE0LD_0LC1RF_1LE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1RD1LC_0LE0RD_0RC1LF_1RE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1178_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE0LD_1LC0LD_1LF0RF_1RE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE0RD_1RC0RD_1RF0LF_1LE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1178_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LE1LF_1LC0RF_1RB---_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RE1RF_1RC0LF_1LB---_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1178_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LE1RF_1LC0LF_0RA1LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RE1LF_1RC0RF_0LA1RG_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1178_15 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE1RB_1RD1RF_0LG---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE1LB_1LD1LF_0RG---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1178_16 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LB1RE_---0RF_1RD0RG_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RB1LE_---0LF_1LD0LG_1RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1178_17 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_1RE1LB_---1LF_1RF0RA_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_1LE1RB_---1RF_1LF0LA_1RF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1178_18 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0LF0RA_0RC1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0RF0LA_0LC1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1178_19 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_1LC0RF_1RE0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_1RC0LF_1LE0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1178_20 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_1RF0RA_1RB---_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_1LF0LA_1LB---_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1178_21 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD1RC_0RE0LD_0LC1RF_0RA---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RA_1RD1LC_0LE0RD_0RC1LF_0LA---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1178_22 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RC_1LA0LD_0LB0RF_1RG---_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1LC_1RA0RD_0RB0LF_1LG---_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1178_23 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RB_0LE0LB_0RC1LF_1LE0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1LB_0RE0RB_0LC1RF_1RE0RF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1178_24 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1RC_1RA1RE_1LF0RE_0LF0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD1LC_1LA1LE_1RF0LE_0RF0RD_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
