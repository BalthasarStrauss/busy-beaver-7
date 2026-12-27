(* BEC7_2050.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2050) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2050_00 : ~halts (TM_from_str "1RB1LG_1RC1RF_0RD0RC_1LD0LE_1LB0LB_1LA1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_2050_01 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LD1LB_1RD0RE_1RA1RF_0RG0RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RB_1RD1RB_1LD0LE_1LA1LF_0LG0LE_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2050_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE0LD_0LC1LB_1RF1RE_1LB1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE0RD_0RC1RB_1LF1LE_1RB1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2050_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_0LC1LB_1RF1RE_1RG1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE0RD_0RC1RB_1LF1LE_1LG1RB_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_2050_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RC0LD_0LC0RE_1RF1RA_1LF0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LC0RD_0RC0LE_1LF1LA_1RF0RG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2050_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1LB1RF_1LD1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1RB1LF_1RD1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2050_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RF1RG_0RA---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LF1LG_0LA---_0RD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2050_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1RG0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1LG0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2050_08 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LA1RF_1LA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RA1LF_1RA0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2050_09 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LA1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2050_10 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG0LC_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2050_11 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG1RB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG1LB_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2050_12 : ~halts (TM_from_str "1RB1RA_1LC0RB_0RE1LD_1LE0LD_0RA0RF_1RG0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0LE1RD_1RE0RD_0LA0LF_1LG0RD_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2050_13 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RE1LD_0LC0LD_1RA1RF_0RG0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0LE1RD_0RC0RD_1LA1LF_0LG0RC_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2050_14 : ~halts (TM_from_str "1RB1RA_1LC1LD_0LG1LD_1LE0RF_1RA0LC_1RD1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RD_0RG1RD_1RE0LF_1LA0RC_1LD1LF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2050_15 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LG1LD_1RB0LD_1RG1RF_1RC---_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_1RG1RD_1LB0RD_1LG1LF_1LC---_1RA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2050_16 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RD1LB_0LE0RD_1RA0LF_---1LG_0LA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2050_17 : ~halts (TM_from_str "1RB1RA_1LC1RF_---1LD_0LE0LD_0RA0RG_0RA1RE_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_---1RD_0RE0RD_0LA0LG_0LA1LE_0RB0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D E [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2050_18 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LC0LD_1RE1LD_1LA0RA_1LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_0RC0RD_1LE1RD_1RA0LA_1RG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2050_19 : ~halts (TM_from_str "1RB1RA_1RC1LA_1RD0LE_1LE0RC_0RB0LF_0LG1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1LD0RE_1RE0LC_0LB0RF_0RG1RD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2050_20 : ~halts (TM_from_str "1RB1RA_1RC1RA_1RD---_1LE0RG_1RA0LF_0LE1LD_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1LD---_1RE0LG_1LA0RF_0RE1RD_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2050_21 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD1RC_1LE0RC_1RA0LF_0LE1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_2050_22 : ~halts (TM_from_str "1RB1RB_0LC0RA_0LF1LD_0LE---_1LB0LE_1RG0LF_0RG1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2050_23 : ~halts (TM_from_str "1RB1RB_0RC0LE_1LD1RA_1LB0RF_0LB0RF_1RD1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RE_1RD1LA_1RB0LF_0RB0LF_1LD1LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2050_24 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LG---_1RB1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
