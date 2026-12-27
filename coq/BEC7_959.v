(* BEC7_959.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 959) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_959_00 : ~halts (TM_from_str "1RB1LG_1RC1LF_0LD1RF_1RE1LD_1LA0RE_0LA0RB_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_959_01 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LB0RD_1RE---_0RF0RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LD_0RB0LD_1LE---_0LF0LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_959_02 : ~halts (TM_from_str "1RB1RA_0LC0RB_1RE1LD_1LC0LG_1LA1LF_1LB1RB_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_959_03 : ~halts (TM_from_str "1RB1RA_0LC1RD_---1LD_0LE0LC_0LF1LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_959_04 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0RC_0LD0LE_1RF1LE_1LA0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0LC_0RD0RE_1LF1RE_1RA0LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_959_05 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LD1LB_0RE0RF_0RA1RF_1LG1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RB_1RD1RB_0LE0LF_0LA1LF_1RG1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_959_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RA0RF_1RG1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1LA0LF_1LG1LC_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_959_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LC0LD_1LE1LB_1LF0LC_1LA0LG_0RA---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C B (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_959_08 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1LD0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1RD0LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_959_09 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG1RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG1LB_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_959_10 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RG1RF_1LA0LG_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LG1LF_1RA0RG_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_959_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG1RF_0LB---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG1LF_0RB---_1RD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_959_12 : ~halts (TM_from_str "1RB1RA_1LC1LF_---1LD_1LE0LD_0RB1RG_0RE0RB_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RF_---1RD_1RE0RD_0LB1LG_0LE0LB_1LF1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_959_13 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_0LC0LD_0RB1RF_0RG---_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_0RC0RD_0LB1LF_0LG---_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_959_14 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_0LC0LD_0RG1RF_0RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_0RC0RD_0LG1LF_0LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_959_15 : ~halts (TM_from_str "1RB1RB_0RC1RA_1LD1RF_1LE0RE_1RB0LE_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LA_1RD1LF_1RE0LE_1LB0RE_---1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_959_16 : ~halts (TM_from_str "1RB1RB_1RC---_1LD1RA_1RE1RD_1LF0RD_1RC0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC---_1RD1LA_1LE1LD_1RF0LD_1LC0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_959_17 : ~halts (TM_from_str "1RB1RC_0LC0RE_0RD1RD_1RE---_1LF1LA_0LG0LF_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LE_0LD1LD_1LE---_1RF1RA_0RG0RF_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_959_18 : ~halts (TM_from_str "1RB1RC_1LC---_0RE1LD_1LC0LD_1RF1RE_1LC0RG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_0LE1RD_1RC0RD_1LF1LE_1RC0LG_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_959_19 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LB_1LE0RF_0RG1RF_---1RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RB_1RE0LF_0LG1LF_---1LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_959_20 : ~halts (TM_from_str "1RB1RD_0LC0LB_1RA1LC_0RB0RE_0RF1RE_1RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RB_1LA1RC_0LB0LE_0LF1LE_1LG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_959_21 : ~halts (TM_from_str "1RB1RD_0RC---_0LD1LG_0RE0LC_1RF0RA_1RG0LB_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0RD1RG_0LE0RC_1LF0LA_1LG0RB_1RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_959_22 : ~halts (TM_from_str "1RB1RD_1LB0LC_1LD1LF_1RE0LG_0RE0RA_1LG---_0LD1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_959_23 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LA0RB_0LA1LE_1RG0LF_0LE1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LD_1RA0LB_0RA1RE_1LG0RF_0RE1RC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_959_24 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
