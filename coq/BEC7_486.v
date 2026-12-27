(* BEC7_486.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 486) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_486_00 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD0RE_1LB1RE_1RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_0RD0LE_1RB1LE_1LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_486_01 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD---_1LB0RE_1RF1LE_1LG0RF_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD---_1RB0LE_1LF1RE_1RG0LF_0RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_486_02 : ~halts (TM_from_str "1RB0LC_0LA1LF_1LD0LG_1RE1LA_1RF1LE_0LD0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_486_03 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LC0LD_1LE1LF_1RF1LD_1LG0RB_1RA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1111 *)
Lemma bec7_486_04 : ~halts (TM_from_str "1RB0LC_1LC0LD_1LA1LC_0RF1RE_1RF1RB_1RG0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RD_1RA1RC_0LF1LE_1LF1LB_1LG0LD_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_486_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_0RF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_486_06 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RA_0LF0LE_1LA1LC_0LB0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LA_0RF0RE_1RA1RC_0RB0RG_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;0;1] [0;0;1] [0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_486_07 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1LG0LE_1LF1LD_1RG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_486_08 : ~halts (TM_from_str "1RB0LD_0LC0RG_---1LD_1LE0LC_1RF1LA_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_486_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1LD_1LA1RF_0RB1RA_0LG0LA_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_486_10 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA---_0LE0RD_0RF1LC_1RD1LG_1LF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_486_11 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD---_1LE0RD_0LB1LE_---1LG_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_486_12 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA0LD_1RE---_1LF1LC_1LG0LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1000 *)
Lemma bec7_486_13 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LE1LA_0RB0RA_1LF1RG_0LA0LD_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0;0;0] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_486_14 : ~halts (TM_from_str "1RB0LE_0LC1RE_1LD1LC_1RB1LF_1RB0RE_---0LG_1RB0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_486_15 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LD1RD_1LA1LD_1LF0RB_0LB---_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_486_16 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1RG0LF_1LE---_0LC1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_486_17 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1LC_0LA0RD_1LF1RG_1LC0LB_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_486_18 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_1RC0RE_0LA1LC_1RC1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LF_1LC0LE_0RA1RC_1LC1LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_486_19 : ~halts (TM_from_str "1RB0LE_1LB1LC_0LD1LD_1RA0LC_1RF0LE_0RF0RG_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_486_20 : ~halts (TM_from_str "1RB0LE_1LC---_1LD1RC_1LE0LD_1RF0RC_1LA0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_1RD1LC_1RE0RD_1LF0LC_1RA0LG_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_486_21 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA1LD_0LB1RG_1RF1LE_0RA0RF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_486_22 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RA1LD_0LB---_1RF1LE_0RA0RF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_486_23 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LC0LF_0LG1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_486_24 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LD_0LF---_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
