(* BEC7_1284.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1284) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1284_00 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1LF_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1RF_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_1284_01 : ~halts (TM_from_str "1RB0RC_0LC1RG_1LD1LD_1LE---_0LF0LE_1LA1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1284_02 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RD1RC_1LE0RD_0LE0LF_1RA1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LD1LC_1RE0LD_0RE0RF_1LA1RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1284_03 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RD1RC_0RE---_1LF0RE_0LF0LG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1LD1LC_0LE---_1RF0LE_0RF0RG_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_1284_04 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_1LG0LE_0RC1LF_1LE1LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LA_1RG0RE_0LC1RF_1RE1RD_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;1;1] [0;0;1] [1;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1284_05 : ~halts (TM_from_str "1RB0RD_0LC0RB_0RD1LA_1RA0LE_1LF0LG_0LD1LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1284_06 : ~halts (TM_from_str "1RB0RD_0LC1LE_0RF1RD_0LB0RA_1LD0RG_1LG---_1RD1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1284_07 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RD_1LE1RG_0RF0LE_0LB1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD0LD_1RE1LG_0LF0RE_0RB1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1284_08 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RG_0RF0LE_0LA---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LG_0LF0RE_0RA---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1284_09 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD---_1LE1RD_1LA0LE_0RB0RG_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD---_1RE1LD_1RA0RE_0LB0LG_0RF1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=01 d1=01 *)
Lemma bec7_1284_10 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_0LC1LB_0RF0RB_1LA0RG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_0RC1RB_0LF0LB_1RA0LG_---1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1284_11 : ~halts (TM_from_str "1RB0RD_1RC---_0LA0RC_1LE0LB_1LF0RF_1RG0LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1284_12 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LD---_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RD_1RD---_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1284_13 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LE_1LF1RF_0LG0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=11 *)
Lemma bec7_1284_14 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_---1LE_1RC0LE_1RG1RA_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_---1RE_1LC0RE_1LG1LA_1RG0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1284_15 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD---_1RE0RA_1LF1LE_1RB1LG_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD---_1LE0LA_1RF1RE_1LB1RG_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1284_16 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RD0LC_1LE1RF_1LC1RG_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LD0RC_1RE1LF_1RC1LG_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1284_17 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RE0LD_0LC0LG_0RF---_1RA0RG_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0LE0RD_0RC0RG_0LF---_1LA0LG_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1284_18 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD0LB_1RE1LG_1RA0RE_0LC0LB_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1284_19 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RA1LD_0LB0RD_1RD1LG_1LG---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1284_20 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE0LD_1LB0LD_0RF0RB_0RG1RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE0RD_1RB0RD_0LF0LB_0LG1LA_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1284_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RG0RF_1RE1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LG0LF_1LE1LE_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1284_22 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA1RF_1RD0RA_1LE0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA1LF_1LD0LA_1RE0LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1284_23 : ~halts (TM_from_str "1RB0RE_1RC0RC_0LD0RB_1RB1LE_1LG1LF_0LA1LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1284_24 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LC0LD_1RA1LD_0RF1RE_1LA---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_0RC0RD_1LA1RD_0LF1LE_1RA---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
