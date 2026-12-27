(* BEC7_514.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 514) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_514_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RE0LD_0LC1LG_0RB1RF_1RB1RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LE0RD_0RC1RG_0LB1LF_1LB1LA_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_514_01 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1RC_1LE0LD_0RA0RG_0LB---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD1LC_1RE0RD_0LA0LG_0RB---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_514_02 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_0LC1LB_1LE1RC_1RB1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA0RD_0RC1RB_1RE1LC_1LB1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_514_03 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RA1LD_0LC0LD_0RF1RA_1RG0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_0LA1RD_0RC0RD_0LF1LA_1LG0LE_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_514_04 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_0LD1LA_1LD0RE_0RC1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_0RD1RA_1RD0LE_0LC1LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_514_05 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RG_0RF0LE_0LD1LC_0RA1RF_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LG_0LF0RE_0RD1RC_0LA1LF_1LC0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_514_06 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RC_0RB0LA_1LF0LG_1RB0LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_514_07 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD0RE_1LA0RC_0LB1LF_---0LG_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LA_1LD0LE_1RA0LC_0RB1RF_---0RG_0RF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G G [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_514_08 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0LB_1LA1RD_1LF0RE_0LF0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD0RB_1RA1LD_1RF0LE_0RF0RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_514_09 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_0LC0LB_1RF1LE_0RG0RF_0LA1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_514_10 : ~halts (TM_from_str "1RB1RF_0LC0LB_0RF1RD_0RE1RD_1LC0RA_1RE1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RB_0LF1LD_0LE1LD_1RC0LA_1LE1RG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_514_11 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RA0RD_1LE1RD_1LC0LE_0RB0LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1LA0LD_1RE1LD_1RC0RE_0LB0RE_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_514_12 : ~halts (TM_from_str "1RB1RF_0LC1LF_---1RD_1RE1LD_0LA0RE_1LG0LF_1LD0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_514_13 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LB0RF_0LB1RB_1RD1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RB0LF_0RB1LB_1LD1RG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_514_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE1RF_1LD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE1LF_1RD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_514_15 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE1RG_0LE0LA_1LE0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE1LG_0RE0RA_1RE0LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_514_16 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LC1RC_1LA1LB_1RG1RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_0RC1LC_1RA1RB_1LG1LB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_514_17 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_0LA1RG_1RB---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_0RA1LG_1LB---_0RD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_514_18 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LE0LD_0LC0RB_0RA1LD_1RE0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_1RE0RD_0RC0LB_0LA1RD_1LE0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0101 *)
Lemma bec7_514_19 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0RD_1RF0RB_0LD0LE_1RA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RE0LD_1LF0LB_0RD0RE_1LA0LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_514_20 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LD0LC_0RE1RA_0RB1RD_1LC1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_1RD0RC_0LE1LA_0LB1LD_1RC1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_514_21 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RC_1LE1RA_0LG1LD_0LG0LE_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_514_22 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0RB_0RA0LE_0LD1LC_0RE1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0LB_0LA0RE_0RD1RC_0LE1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_514_23 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LG_0RE0LD_1LC1RA_0RB---_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0RG_0LE0RD_1RC1LA_0LB---_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_514_24 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD1LG_1LE1RC_1RD0LF_0RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1LD1RG_1RE1LC_1LD0RF_0LB0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
