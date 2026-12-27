(* BEC7_578.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 578) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_578_00 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD1LE_0RD1LA_1LC0RE_1RB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD1RE_0LD1RA_1RC0LE_1LB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_578_01 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD---_0RE0RD_1RF0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1LD---_0LE0LD_1LF0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_578_02 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RC0LD_1RF0RE_1RD---_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0LC_1LC0RD_1LF0LE_1LD---_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_578_03 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LF0LD_0RE---_1LA1RE_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_578_04 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LD0RC_1RB1LE_1RC0LF_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_578_05 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD1LF_1LA0LE_---0RD_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_578_06 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LG_1RE1LD_0LF0RE_0RD1LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_578_07 : ~halts (TM_from_str "1RB0LC_1LA1LG_0LD0RC_1RE1LF_1RC1LE_---0LG_1RE0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_578_08 : ~halts (TM_from_str "1RB0LC_1LA1LG_1RD1LF_1RE1LD_0LC0RE_---0LG_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_578_09 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RD1LB_0LE0RD_0RF1LF_0LG0LC_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_578_10 : ~halts (TM_from_str "1RB0LC_1RC0RB_0LD1LE_1LA1LE_0LF1LA_1RB1LG_1LF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_578_11 : ~halts (TM_from_str "1RB0LC_1RC0RD_0LB0LC_1RE1LG_0LF0RE_1LA1LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_578_12 : ~halts (TM_from_str "1RB0LC_1RC1LF_1RD0LD_1LE0RD_0LB1LE_---1LG_0RA0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_578_13 : ~halts (TM_from_str "1RB0LC_1RC1RA_0LD0RA_---1LE_1RF0LE_1LD0RG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LA_0RD0LA_---1RE_1LF0RE_1RD0LG_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_578_14 : ~halts (TM_from_str "1RB0LD_0LC1LG_---1LD_1LE0LC_1RF1LA_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_578_15 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RB1LD_1LC0LA_0RG0RF_1RB0RF_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_578_16 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD1RC_0RE0LD_1LC1RB_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RD1LC_0LE0RD_1RC1LB_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_578_17 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RE1LA_---0LB_1RF1LE_1RG0RF_0LC1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_578_18 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD---_1LA1LE_1LA1LF_1LD1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_578_19 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LF1LC_1RC1RA_0LG1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RF1RC_1LC1LA_0RG1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_578_20 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_0LG1LC_1RC1RA_1RC1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_0RG1RC_1LC1LA_1LC1LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_578_21 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RF1RE_---1RB_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LF1LE_---1LB_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_578_22 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RF1RE_---1RB_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LF1LE_---1LB_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_578_23 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RG0RF_0RC---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LG0LF_0LC---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_578_24 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD---_0LA1LE_1LA0RF_1RE1RF_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD---_0RA1RE_1RA0LF_1LE1LF_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
