(* BEC7_1368.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1368) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1368_00 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RD1LB_1RG1RE_0RF0LE_1RC0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_0LD1RB_1LG1LE_0LF0RE_1LC0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1368_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RF1RG_1LF1LB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1LF1LG_1RF1RB_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1368_02 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0RE1LE_1RF1LE_---1RG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0LE1RE_1LF1RE_---1LG_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1368_03 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LA1RF_0RG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RA1LF_0LG0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1368_04 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LD0RF_0RG1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RD0LF_0LG1LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1368_05 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_---1LD_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_---1RD_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1368_06 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RG1RF_1LG0RC_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LG1LF_1RG0LC_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1368_07 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RF0RE_0LC1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LF0LE_0RC1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1368_08 : ~halts (TM_from_str "1RB1RA_1LC0RF_---1LD_0LE0LD_0RA1RA_0RA1RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_---1RD_0RE0RD_0LA1LA_0LA1LG_1RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1368_09 : ~halts (TM_from_str "1RB1RA_1RC1RA_1RD1RC_1LE0RC_1RA0LF_0LG1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1LD1LC_1RE0LC_1LA0RF_0RG1RD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1368_10 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD0RA_1RE---_1LB0RG_0LB1LE_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1LD0LA_1LE---_1RB0LG_0RB1RE_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1368_11 : ~halts (TM_from_str "1RB1RB_1LC0RF_---0LD_1RE1LD_1RB1LG_1RA0RB_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1368_12 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0RB_1RF0LE_0LD1LC_---1RG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_1RD0LB_1LF0RE_0RD1RC_---1LG_0RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1368_13 : ~halts (TM_from_str "1RB1RC_0LA1RG_1LD0LC_0RG1RE_---1RF_1LC1RF_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LG_1RD0RC_0LG1LE_---1LF_1RC1LF_0LB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1368_14 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA0RD_1LE1RD_0LC0LE_---1RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1LA0LD_1RE1LD_0RC0RE_---1LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1368_15 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_---1RG_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_---1LG_1RD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1368_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LE0RD_0RC---_1RA1LB_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LF_1RE0LD_0LC---_1LA1RB_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1368_17 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1RC_1LE0LD_0LF0LD_1LA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD1LC_1RE0RD_0RF0RD_1RA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1368_18 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RE1LD_1LC0LD_1RB1RE_0RA1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_0LE1RD_1RC0RD_1LB1LE_0LA1LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1368_19 : ~halts (TM_from_str "1RB1RC_1LC1RA_0RA1LD_1RA1LE_---1RF_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LA_0LA1RD_1LA1RE_---1LF_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1368_20 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RC_1LE0LD_0RF1RA_0RG1RE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1368_21 : ~halts (TM_from_str "1RB1RC_1RC---_1RD1RA_1LE0RG_0LE0LF_1LA0LA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1LD1LA_1RE0LG_0RE0RF_1RA0RA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1368_22 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LB_1RE0RG_0RF1RG_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RB_1LE0LG_0LF1LG_1RB0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1368_23 : ~halts (TM_from_str "1RB1RD_1LC---_0RD0LD_1RE0RA_1LF1RE_1LG0LF_0RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0LD0RD_1LE0LA_1RF1LE_1RG0RF_0LG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1368_24 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RE1RA_1LB1RD_0RF1RC_0RG1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LE1LA_1RB1LD_0LF1LC_0LG1LE_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B [1] [0] [1] [1] 5000%N. Qed.
