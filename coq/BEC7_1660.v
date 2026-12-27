(* BEC7_1660.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1660) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1660_00 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1LF_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1RF_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1660_01 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_0LA1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_0RA1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0010 *)
Lemma bec7_1660_02 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0RD_1LF0LE_1LD0LD_1RG0LC_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LF0LD_1RF0RE_1RD0RD_1LG0RC_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1660_03 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA1LE_1LD1LF_1RA0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1660_04 : ~halts (TM_from_str "1RB1RC_1LC0RE_---1RD_1RE1RD_1LF0RD_1RA0LG_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_---1LD_1LE1LD_1RF0LD_1LA0RG_0RF1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1660_05 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RG1LD_1RA1RE_1LF0RE_0LF0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_0LG1RD_1LA1LE_1RF0LE_0RF0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1660_06 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LD0RG_1LB0LE_1LB1LF_0LB---_1RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1660_07 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LC_1RE0RG_0RF1RE_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RC_1LE0LG_0LF1LE_1RB0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1660_08 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RF_0RE1RG_0LC1RE_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LF_0LE1LG_0RC1LE_1RB0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_1660_09 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LD0LC_1RE0LB_0RF0RA_0LA0RG_0LE---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1660_10 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RG---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LG---_1RA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1660_11 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LA1LE_1LB0LF_---1LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1660_12 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_0LG0LF_---1LD_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1660_13 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1LA0LF_---1LD_1LE0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1660_14 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1660_15 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD0LF_1LE0RE_0RD0LA_1LC1LG_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0101 *)
Lemma bec7_1660_16 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LC0RA_1LE1RG_0RB0LF_1LE0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_1RC0LA_1RE1LG_0LB0RF_1RE0RF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;1;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1660_17 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1LE_0LG1RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1RE_0RG1LF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1660_18 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RC_1LE1LG_1RA0RF_1LB1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RB_1RD1LC_1RE1RG_1LA0LF_1RB1LF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1660_19 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA1RC_0LE1RG_1LF0RE_0LF0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA1LC_0RE1LG_1RF0LE_0RF0RA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1660_20 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RF_0RA0LE_1LF1RE_0LD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD0LF_0LA0RE_1RF1LE_0RD0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=010 *)
Lemma bec7_1660_21 : ~halts (TM_from_str "1RB1RE_1LB0RC_1LD0LC_0RA0LC_1RF1LG_1RA---_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB0LC_1RD0RC_0LA0RC_1LF1RG_1LA---_0LB0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F C C [1;1] [0;0] [0;1;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1660_22 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RC_1LE0LD_0RF0RG_1RC1RE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD1LC_1RE0RD_0LF0LG_1LC1LE_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1660_23 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_1RA0RD_1LG1LF_---0LE_1RC0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1660_24 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD1RC_1LE0LD_0RA1RC_1RG0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD1LC_1RE0RD_0LA1LC_1LG0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
