(* BEC7_2063.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2063) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_2063_00 : ~halts (TM_from_str "1RB0RD_1RC1LG_0LA0RC_1LE1LE_1LF0RF_1LB0LD_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2063_01 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_0RG1LE_1RC0LE_0RG0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_0LG1RE_1LC0RE_0LG0RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2063_02 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LA0LC_1LC1RD_0RF---_0LB1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LE_1RA0RC_1RC1LD_0LF---_0RB1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_2063_03 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0LE_1LC0RA_1LF0LE_1RA1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1LD0RE_1RC0LA_1RF0RE_1LA1RC_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [0;1;1;1] [0;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2063_04 : ~halts (TM_from_str "1RB0RE_1LC0LD_0RA1LD_0LB---_1RE0RF_0RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_0LA1RD_0RB---_1LE0LF_0LG0LF_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2063_05 : ~halts (TM_from_str "1RB0RE_1LC0RB_0RD1RC_1LE1RA_1LF---_1LG0LF_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_0LD1LC_1RE1LA_1RF---_1RG0RF_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_2063_06 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1LA_1LD1RF_1RG0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1RA_1RD1LF_1LG0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_2063_07 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1LA_1RF1RF_0RG0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1RA_1LF1LF_0LG0LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2063_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1LE_0RF0RG_0RA1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1RE_0LF0LG_0LA1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2063_09 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RE0LD_1RA0LC_0RF1RG_1LA1LC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LE0RD_1LA0RC_0LF1LG_1RA1RC_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2063_10 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RG0RF_1LF1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LG0LF_1RF1LE_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2063_11 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LE0RF_0LB1RF_1RA1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RE0LF_0RB1LF_1LA1RG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2063_12 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD---_1RA1LD_0RF1RE_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD---_1LA1RD_0LF1LE_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2063_13 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD1RG_1LA1RD_1LF1RE_0LA0LF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD1LG_1RA1LD_1RF1LE_0RA0RF_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2063_14 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD1RC_1LA0LD_0RA0LF_1LG1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LE_1RD1LC_1RA0RD_0LA0RF_1RG1LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2063_15 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LC0LD_1RA1LD_1RF1RE_1LC0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_0RC0RD_1LA1RD_1LF1LE_1RC0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2063_16 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_0RE0LD_1LC1RA_1RE0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2063_17 : ~halts (TM_from_str "1RB0RF_0LC0LA_1LE1LD_0LC0LB_1RF---_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2063_18 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE---_1RC1LG_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE---_1LC1RG_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2063_19 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE1RF_1LA---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE1LF_1RA---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_2063_20 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0LF_1LE1LD_1RB0LE_1RG0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0RF_1RE1RD_1LB0RE_1LG0LD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_2063_21 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE1LB_1RB0LE_1RG---_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE1RB_1LB0RE_1LG---_1RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_2063_22 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD1RC_1RD1LE_---1LA_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD1LC_1LD1RE_---1RA_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2063_23 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE---_1LE0RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE---_1RE0LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2063_24 : ~halts (TM_from_str "1RB0RF_0RC1RE_0RD1RE_1LE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LE_0LD1LE_1RE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
