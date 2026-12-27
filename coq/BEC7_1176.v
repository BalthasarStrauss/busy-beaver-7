(* BEC7_1176.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1176) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1176_00 : ~halts (TM_from_str "1RB0RD_1RC1RE_0RD---_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LE_0LD---_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1176_01 : ~halts (TM_from_str "1RB0RE_0RC---_1LC1LD_0LA0LD_1RF0RF_1LD1RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RC1RD_0RA0RD_1LF0LF_1RD1LG_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1176_02 : ~halts (TM_from_str "1RB0RE_0RC1LA_1RD1LC_0LB0RD_1LG1LF_0LG---_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1176_03 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_0LA1RG_1LF1RE_0LA0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_0RA1LG_1RF1LE_0RA0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1176_04 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_1LA0RG_1LF1RE_0LA0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_1RA0LG_1RF1LE_0RA0RF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1176_05 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD0RG_0RA1RE_1LF1RE_0LD0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD0LG_0LA1LE_1RF1LE_0RD0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1176_06 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RA1LD_0LB0RD_1RD1LG_1RG---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1176_07 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RE0LD_0LC0LG_0RF---_1RA0RC_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0LE0RD_0RC0RG_0LF---_1LA0LC_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1176_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE0LD_0LB0LD_1RC1RF_0RG---_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE0RD_0RB0RD_1LC1LF_0LG---_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1176_09 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1RC_0RB0LD_0RF0RG_1LA1RE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1LC_0LB0RD_0LF0LG_1RA1LE_---1RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1176_10 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LD0LC_0RE0LB_1RF0LE_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0RD0RC_0LE0RB_1LF0RE_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1176_11 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA1RF_1RD0RG_0LE0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA1LF_1LD0LG_0RE0RB_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1176_12 : ~halts (TM_from_str "1RB0RE_1RC0LA_0RD0LC_1LA1RA_1LF0RG_1LC1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RA_0LD0RC_1RA1LA_1RF0LG_1RC1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=001 *)
Lemma bec7_1176_13 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RA_1LE0LD_1LF0RG_1RB---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LA_1RE0RD_1RF0LG_1LB---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D E [0] [1] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1176_14 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0RB_1LA---_1LF1RE_0LA0LF_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD0LB_1RA---_1RF1LE_0RA0RF_1LE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1176_15 : ~halts (TM_from_str "1RB0RE_1RC1RG_0RD0RB_1RE---_1LF1RE_0LA0LF_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_0LD0LB_1LE---_1RF1LE_0RA0RF_1RA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1176_16 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD0RD_1RA0LE_1LD0LF_1RA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD0LD_1LA0RE_1RD0RF_1LA1RE_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A F (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;1;0] [1;0;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1176_17 : ~halts (TM_from_str "1RB0RF_0LC---_1RC1RD_1LE0RF_0LE0LC_0RD1RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LC1LD_1RE0LF_0RE0RC_0LD1LG_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_1176_18 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RF1RD_1LE1RF_1LG1RA_0RD0RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RB_0LF1LD_1RE1LF_1RG1LA_0LD0LE_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1176_19 : ~halts (TM_from_str "1RB0RF_0LC0LG_---1LD_0LE1LD_1RF0LD_1RA0RA_0RD1LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat D A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1176_20 : ~halts (TM_from_str "1RB0RF_0LC0LG_---1LD_0LE1LD_1RF0LD_1RA0RA_1RF1LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat D A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1176_21 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0LG_1LE1LG_1RA0LD_0RA1RE_0RC1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1176_22 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_0RE0LD_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_0LE0RD_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1176_23 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_0RE1LE_1LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_0LE1RE_1RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1176_24 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE0LF_1RB0LE_0RG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE0RF_1LB0RE_0LG---_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
