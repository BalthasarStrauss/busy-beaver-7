(* BEC7_1143.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1143) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1143_00 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_1RE0RD_0LF0LG_0LG1LF_0LA1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1143_01 : ~halts (TM_from_str "1RB1LG_1LC0LD_0LG1RD_1RE1LD_0RF0RE_0LB1RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1143_02 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LG1RD_0LB1LE_1RF1LE_1RD0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1143_03 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RB_0RE1RC_1LF0RE_0LF1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LB_0LE1LC_1RF0LE_0RF1LG_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1143_04 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RC_0LE0LD_1RE0RF_1LD1RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LC_0RE0RD_1LE0LF_1RD1LG_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1143_05 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LC0LD_1RE1RD_0RG0RF_1RC---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1143_06 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD---_1RE1RD_1LF0RE_0LF0LA_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD---_1LE1LD_1RF0LE_0RF0RA_0LG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1143_07 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LB1RC_0LG1LE_1RF1LE_1RC0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1143_08 : ~halts (TM_from_str "1RB1LG_1RC1LF_0LC1LD_0LG1LE_1RF0LE_0RF0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1143_09 : ~halts (TM_from_str "1RB1RA_0LB0RC_1LD1RF_1LE0RG_1RB0LE_1RA1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RB0LC_1RD1LF_1RE0LG_1LB0RE_1LA1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1143_10 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0RA_1LB1LF_0LB1RC_---1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RE_1RD0LA_1RB1RF_0RB1LC_---1LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1010 *)
Lemma bec7_1143_11 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1LF_1RE---_1LB0RE_1LG1LC_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1RF_1LE---_1RB0LE_1RG1RC_1LA0RF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1143_12 : ~halts (TM_from_str "1RB1RA_0RC1LC_1RD0RA_1LE---_1LF1RE_0LG0LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RC_1LD0LA_1RE---_1RF1LE_0RG0RF_0LA0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1143_13 : ~halts (TM_from_str "1RB1RA_1LC---_1RG1LD_1RA1LE_1LG0RF_0RE1RE_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_1LG1RD_1LA1RE_1RG0LF_0LE1LE_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1143_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1LB0RF_1LB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1RB0LF_1RB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1143_15 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RC1RF_1RA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1LC1LF_1LA1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1143_16 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LE1LB_1LB1RF_0LC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RE1RB_1RB1LF_0RC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1143_17 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1LA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1RA0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1143_18 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0RE1LD_1RF1LE_---1RG_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0LE1RD_1LF1RE_---1LG_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1143_19 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RB1RF_0RG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LB1LF_0LG0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1143_20 : ~halts (TM_from_str "1RB1RA_1LC0RB_0RF1LD_1LE0LD_0RA1LG_---0RG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0LF1RD_1RE0RD_0LA1RG_---0LG_0RE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_1143_21 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LE0RD_0RA1LC_0LD0LE_---1RG_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1RE0LD_0LA1RC_0RD0RE_---1LG_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E D [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1143_22 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LC0LD_1RE1LD_1RA0RA_1LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_0RC0RD_1LE1RD_1LA0LA_1RG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1143_23 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LE1LD_0LC1LC_1RF0LE_0RF0RA_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1143_24 : ~halts (TM_from_str "1RB1RB_1RC---_1LD1RA_1RE1RD_1LF0RD_0RA0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC---_1RD1LA_1LE1LD_1RF0LD_0LA0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
