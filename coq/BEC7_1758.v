(* BEC7_1758.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1758) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1758_00 : ~halts (TM_from_str "1RB0RB_0LC0RB_1RA1LD_0LE1LD_0RB0LF_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1758_01 : ~halts (TM_from_str "1RB0RB_0LC1RA_1RG1RD_1LE---_0RF0LE_0LD1RC_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LA_1LG1LD_1RE---_0LF0RE_0RD1LC_1RA0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1758_02 : ~halts (TM_from_str "1RB0RB_0LC1RB_1RF1RD_1LE0RD_0LE1LC_---1RG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LB_1LF1LD_1RE0LD_0RE1RC_---1LG_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1758_03 : ~halts (TM_from_str "1RB0RB_0RC0RA_1RD1RG_1LE1RD_0LF0LE_0RA1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LA_1LD1LG_1RE1LD_0RF0RE_0LA1RD_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E F [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1758_04 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0RA_1LE1RD_0LF0LE_0RA0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LG_1LD0LA_1RE1LD_0RF0RE_0LA0RD_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1758_05 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LC1LD_1RD1RE_0RF0LB_1LA1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LB_0RC1RD_1LD1LE_0LF0RB_1RA1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1758_06 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LC1LD_1RD1RE_0RF1LA_1RG---_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LB_0RC1RD_1LD1LE_0LF1RA_1LG---_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1758_07 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE1LC_0RB0RF_1RE0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE1RC_0LB0LF_1LE0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=001 *)
Lemma bec7_1758_08 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RA_0LG0LE_1LF0LE_1RB1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LA_0RG0RE_1RF0RE_1LB1RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_1758_09 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD0RF_---1LE_1RC0LE_1RA1RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD0LF_---1RE_1LC0RE_1LA1LG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1758_10 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_1LE0RD_0LE0LF_1RA1LF_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LG_0LD---_1RE0LD_0RE0RF_1LA1RF_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1758_11 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RC_1LE0RD_0LE0LF_1RG1LF_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_1758_12 : ~halts (TM_from_str "1RB0RC_0LA1RF_0LD1RG_1LE0LE_1LA0LD_0RF0RA_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1758_13 : ~halts (TM_from_str "1RB0RC_0LA1RF_1LD0RF_0LE0LD_1LF---_0RG1RB_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LF_1RD0LF_0RE0RD_1RF---_0LG1LB_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1758_14 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF0RC_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF0LC_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1758_15 : ~halts (TM_from_str "1RB0RC_1LA0LE_0LE1LD_1LC0LB_0RF0LF_1RG---_1LC0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1758_16 : ~halts (TM_from_str "1RB0RC_1LB1LC_1RD0LC_0RD1RE_1LF0RE_0LB1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1758_17 : ~halts (TM_from_str "1RB0RC_1LC---_1RE1LD_1RA0LA_1RF1RD_1LG1RF_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LE1RD_1LA0RA_1LF1LD_1RG1LF_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1758_18 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RE0LD_1LC0LC_1LG1RF_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_0LE0RD_1RC0RC_1RG1LF_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1758_19 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RE0LD_1LC0LC_0RG0LF_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1LE0RD_1RC0RC_0LG0RF_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1758_20 : ~halts (TM_from_str "1RB0RD_0RC0LG_1RD---_1RE0RD_0LF1RA_0LB1LG_1LF0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1758_21 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RG_1LE0RF_0LE0LF_1RB1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LB_1RD1LG_1RE0LF_0RE0RF_1LB1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_1758_22 : ~halts (TM_from_str "1RB0RD_1LC---_1LD1RA_0RE0LB_1LB1RF_1LG0RF_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RD1LA_0LE0RB_1RB1LF_1RG0LF_0RG1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1758_23 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LF1RA_0RE0RG_0LB1RD_0RE0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RF1LA_0LE0LG_0RB1LD_0LE0RB_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_1758_24 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RA0LB_1RE1RF_1RC1LF_0RG0RA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.
