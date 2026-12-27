(* BEC7_216.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 216) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_216_00 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LD1LC_1RA0LE_0LG1LF_1RA0RA_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_216_01 : ~halts (TM_from_str "1RB1RC_0LA1RF_1LD0LG_0LE1LC_1RF0LE_0RF0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_216_02 : ~halts (TM_from_str "1RB1RC_0RC---_1LC1RD_1RA0LE_0LD1LF_1LD0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RC1LD_1LA0RE_0RD1RF_1RD0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_216_03 : ~halts (TM_from_str "1RB1RC_1LC1RB_0LD0LC_1LE0RE_0RF0LC_1RA1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LB_0RD0RC_1RE0LE_0LF0RC_1LA1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_216_04 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_1RE0RG_1RF1RG_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_1LE0LG_1LF1LG_1RB0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_216_05 : ~halts (TM_from_str "1RB1RD_0RC1RF_1RD---_1LE0RD_0LE1LA_0RG1LA_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LF_1LD---_1RE0LD_0RE1RA_0LG1RA_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_216_06 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA0LB_0RE---_1RG0RF_1RE---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA0RB_0LE---_1LG0LF_1LE---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_216_07 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA0RD_0RE1LB_1RG0RF_1RE---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA0LD_0LE1RB_1LG0LF_1LE---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_216_08 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA1LC_---0RE_1RF1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA1RC_---0LE_1LF1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_216_09 : ~halts (TM_from_str "1RB1RD_1RC---_0LD1LE_0RF0LC_1LD0RG_1LB0RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0RD1RE_0LF0RC_1RD0LG_1RB0LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_216_10 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA1RG_1RE1RD_1LB0RD_0LB1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RF_1RA1LG_1LE1LD_1RB0LD_0RB1RE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_216_11 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LB0LF_0LG1RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_216_12 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RE1RF_1LC1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LE1LF_1RC1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_216_13 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_1LC1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_1RC1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_216_14 : ~halts (TM_from_str "1RB1RE_0RC0RB_0LD0RD_0LE---_0RG1LF_1RA0LG_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_216_15 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0LC0RG_1LF0RE_0LF0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0RC0LG_1RF0LE_0RF0RA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_216_16 : ~halts (TM_from_str "1RB1RE_1LC---_1LG1LD_1RA0LF_1LD0RE_0LB1LC_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_216_17 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF1LE_0LG1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF1RE_0RG1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_216_18 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RE0LD_0LC1LB_1RB1RF_0LD0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LE0RD_0RC1RB_1LB1LF_0RD0LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_216_19 : ~halts (TM_from_str "1RB1RE_1LC0RB_0RA0LD_1LC0LC_1RF---_1RG0RF_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0LA0RD_1RC0RC_1LF---_1LG0LF_1RD0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_216_20 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LC1LD_1RA1RE_0RA1LF_1LC0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RC1RD_1LA1LE_0LA1RF_1RC0LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_216_21 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LC1LD_1RA1RG_0RB1RF_1RE---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0RC1RD_1LA1LG_0LB1LF_1LE---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_216_22 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA0LA_0RF---_0RG0RF_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA0RA_0LF---_0LG0LF_1RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_216_23 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LD1RC_0RB0LD_1LF0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_1RD1LC_0LB0RD_1RF0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_216_24 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RC_0LE0LD_1RF1LF_0RA0RG_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD1LC_0RE0RD_1LF1RF_0LA0LG_0LD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.
