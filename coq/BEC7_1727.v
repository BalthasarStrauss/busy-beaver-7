(* BEC7_1727.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1727) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1727_00 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LB_1LE0RA_1LF1RE_0RG0LF_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD0RB_1RE0LA_1RF1LE_0LG0RF_1RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1727_01 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1LE0RE_0RD0LA_1LC1LG_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1727_02 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LA0LF_0LG1RF_---1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1727_03 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LE0LG_1LF0LB_1LB0LB_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1727_04 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LC1LA_1LC0RD_---1RF_0LA1RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RE_0RC1RA_1RC0LD_---1LF_0RA1LG_0LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1727_05 : ~halts (TM_from_str "1RB1RE_0LC---_0LC1LD_1RA1RG_0RF1RD_0LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RC1RD_1LA1LG_0LF1LD_0RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1727_06 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LC_1RA1LA_1RG0LF_0LE1LE_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1727_07 : ~halts (TM_from_str "1RB1RE_0LC0LF_1LD1LB_1RE1LD_1RF0RE_0LC1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1727_08 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0LA1RG_1LF0RE_0LF0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0RA1LG_1RF0LE_0RF0RA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1727_09 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RC_1LE0LD_0RF0RG_1RC1LG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD1LC_1RE0RD_0LF0LG_1LC1RG_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1727_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0LC1LB_0LF1RG_1RG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE0RD_0RC1RB_0RF1LG_1LG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1727_11 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0RD_0RC1LB_---1RD_0LG0LF_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C D [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1727_12 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LC1LB_1RG1RF_0RB---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RC1RB_1LG1LF_0LB---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1727_13 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LC1LD_1RA1RE_0RG1LF_1LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_0RC1RD_1LA1LE_0LG1RF_1RC0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1727_14 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RE0LC_1LF1RF_0RA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LE0RC_1RF1LF_0LA0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1727_15 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RC_0LA1LD_0LF0LD_1LA1LG_1LE1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1727_16 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RB_1LE0LE_1RF0LD_0RA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LB_1RE0RE_1LF0RD_0LA0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1727_17 : ~halts (TM_from_str "1RB1RE_1RC0RE_0RD---_1LA1RB_0RF1LA_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LE_0LD---_1RA1LB_0LF1RA_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1727_18 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD1RF_1LE1RD_0RC0LE_0RA0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD1LF_1RE1LD_0LC0RE_0LA0LB_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1727_19 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD0RF_0LD0LA_1LD0RE_1LA1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD0LF_0RD0RA_1RD0LE_1RA1LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1727_20 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_1RD0RF_0RG0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_1LD0LF_0LG0LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1727_21 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RA0RD_---1LE_1LB1RG_1RD0RD_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_0LA0LD_---1RE_1RB1LG_1LD0LD_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1727_22 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_0RB1RF_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_0LB1LF_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1727_23 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_1RD1RA_0LE1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_1LD1LA_0RE1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=11 *)
Lemma bec7_1727_24 : ~halts (TM_from_str "1RB1RF_1LC0RB_1RF1LD_1RE0LD_1LC1LA_1RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_1LF1RD_1LE0RD_1RC1RA_1LG1LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.
