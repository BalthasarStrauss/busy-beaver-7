(* BEC7_2106.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2106) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2106_00 : ~halts (TM_from_str "1RB0RF_0RC0LF_0LD---_0LE0LD_1RA1LE_0RG1RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RF_0RD---_0RE0RD_1LA1RE_0LG1LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2106_01 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD---_1RE1RD_1LF0RA_1RB1LB_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD---_1LE1LD_1RF0LA_1LB1RB_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2106_02 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE1LC_1LB---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE1RC_1RB---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_2106_03 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0LF_1LE1LB_1RB0LE_0RG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0RF_1RE1RB_1LB0RE_0LG---_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_2106_04 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE1LD_1RB0LE_1LG0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE1RD_1LB0RE_1RG0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2106_05 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1RD_1LE1RA_1RB0LE_0RB0RG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1LD_1RE1LA_1LB0RE_0LB0LG_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2106_06 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1LE---_0LC1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1RE---_0RC1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2106_07 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1LE---_0RC1LE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1RE---_0LC1RE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2106_08 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE0LC_1RC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE0RC_1LC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2106_09 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_0RE0LA_1RA---_0RG---_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_0LE0RA_1LA---_0LG---_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2106_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_1RF---_0RA0RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_0RB1LE_1LF---_0LA0LG_0RA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2106_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LB1RE_0RA1RE_0LE0RG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RB1LE_0LA1LE_0RE0LG_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2106_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LB1RE_0RA1RE_1LG1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RB1LE_0LA1LE_1RG1LF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2106_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LB1RE_1LF1RE_---1RG_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RB1LE_1RF1LE_---1LG_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2106_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RE0LD_1LB0LC_---0LA_1LG0RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LE0RD_1RB0RC_---0RA_1RG0LG_1RA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2106_15 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_---0RA_0RG1RA_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_0LG1LA_0RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2106_16 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RD0LC_0LE0LF_0RA1LC_1RA0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1LD0RC_0RE0RF_0LA1RC_1LA0LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2106_17 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LA1RD_---0RE_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1RA1LD_---0LE_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_2106_18 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD---_1RE1RA_0LF1RF_0RA1LB_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_1LD---_1LE1LA_0RF1LF_0LA1RB_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B G G (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_2106_19 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RA_1LE0LD_1RB1LF_1RC0RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LA_1RE0RD_1LB1RF_1LC0LG_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_2106_20 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RA_1LE0LD_1RB1LF_1RC0RG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LA_1RE0RD_1LB1RF_1LC0LG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2106_21 : ~halts (TM_from_str "1RB0RF_1RC0RD_0LB---_1LE1RD_1RA0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LD_0RB---_1RE1LD_1LA0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2106_22 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD1RC_1LE0LD_0RA1LC_1LA1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD1LC_1RE0RD_0LA1RC_1RA1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2106_23 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD1LA_1RA1LE_1RB0LE_0RG1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD1RA_1LA1RE_1LB0RE_0LG1LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2106_24 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0RD_1LE1RD_---0RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD0LD_1RE1LD_---0LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
