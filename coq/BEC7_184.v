(* BEC7_184.v — 24 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 184) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_184_00 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RC_0LD0LE_1RA1RC_---1RG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD0LC_0RD0RE_1LA1LC_---1LG_0LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_184_01 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RC_1LE0LD_1RA0RF_0RE0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LC_1RE0RD_1LA0LF_0LE0RC_---1RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_184_02 : ~halts (TM_from_str "1RB1RF_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_184_03 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0RG_1LE0LD_1RF1LD_1RA0RF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_184_04 : ~halts (TM_from_str "1RB1RF_1RC1RF_1RD0RE_0LC---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LF_1LD0LE_0RC---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_184_05 : ~halts (TM_from_str "1RB1RG_0LC---_0RE1LD_0LC0LD_1RF0RE_0RG1RC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LE1RD_0RC0RD_1LF0LE_0LG1LC_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=00 d1=10 *)
Lemma bec7_184_06 : ~halts (TM_from_str "1RB1RG_0LC0RD_0RF1LD_0LE---_1LC0LD_1LG0RF_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LD_0LF1RD_0RE---_1RC0RD_1RG0LF_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D C [0;0] [1;0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_184_07 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RD1RC_1LE0RC_0LE0LF_1RA1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LF_0LD1LC_1RE0LC_0RE0RF_1LA1LD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_184_08 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1RF_0LD1LA_0LA---_0RD1RC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1LF_0RD1RA_0RA---_0LD1LC_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_184_09 : ~halts (TM_from_str "1RB1RG_0RC1LA_1RD0LB_1RE0RF_1LF0RA_---1LB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RA_1LD0RB_1LE0LF_1RF0LA_---1RB_0RE0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B A [1] [1] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_184_10 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RC_0LD1LA_0RF1RG_---1RC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LC_0RD1RA_0LF1LG_---1LC_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_184_11 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1RA_1RE1LB_1LF1RD_1RC0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD1LA_1LE1RB_1RF1LD_1LC0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_184_12 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0LE0LD_1RE0RF_1LD1RA_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0RE0RD_1LE0LF_1RD1LA_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_184_13 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LF0LD_1LE---_1LC1LA_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_184_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF0LD_0LE1LB_1RA0LD_0RG---_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF0RD_0RE1RB_1LA0RD_0LG---_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_184_15 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LD_0LE1LB_0RF0LD_0RB---_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LD0RD_0RE1RB_0LF0RD_0LB---_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_184_16 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC0LD_0LE1RG_0RF1LD_1RA---_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC0RD_0RE1LG_0LF1RD_1LA---_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_184_17 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RA1RF_1RA0RC_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LA1LF_1LA0LC_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_184_18 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_0RE0RF_1RD1LF_1LB---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_0LE0LF_1LD1RF_1RB---_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_184_19 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_0RE0RF_1RA1RD_0RE0LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_0LE0LF_1LA1LD_0LE0RB_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_184_20 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LE0RD_0LF0RC_1LA1LF_1RA1LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_184_21 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LC_1LE1RF_1LC1RE_---0RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0LD0RC_1RE1LF_1RC1LE_---0LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_184_22 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RF_1LE1RE_1RD0LF_0RB0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1LF_1RE1LE_1LD0RF_0LB0RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_184_23 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD1RF_1LE1RD_0RC0LE_1LE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD1LF_1RE1LD_0LC0RE_1RE0LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
