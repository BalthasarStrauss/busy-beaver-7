(* BEC7_1744.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1744) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1744_00 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD1RC_0RE0RC_1LF1RE_0LG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD1LC_0LE0LC_1RF1LE_0RG0RF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1744_01 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LB1RE_---0RC_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RB1LE_---0LC_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1744_02 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD---_0LD0LA_1LF0RF_1RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_0RD---_0RD0RA_1RF0LF_1LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1744_03 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RC_0LD1LA_1RC0RF_---1RG_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LC_0RD1RA_1LC0LF_---1LG_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1744_04 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD---_0RE1RD_1LF1RG_0LA0LF_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1LD---_0LE1LD_1RF1LG_0RA0RF_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1744_05 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD1RG_0LD0LA_---0RF_1RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1LD1LG_0RD0RA_---0LF_1LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1744_06 : ~halts (TM_from_str "1RB1LB_0LC---_0LA1LD_1RE1LC_1RF1LE_0RG0RF_1RC0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1744_07 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RE0LD_1RF---_1LG1RC_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LE0RD_1LF---_1RG1LC_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1744_08 : ~halts (TM_from_str "1RB1LB_1RC1LB_1RD0RE_0LE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RB_1LD0LE_0RE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1744_09 : ~halts (TM_from_str "1RB1LB_1RC1LF_0RD0RC_1RE0RG_1LF1RE_0LA0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RF_0LD0LC_1LE0LG_1RF1LE_0RA0RF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1744_10 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0RE_1RF1RE_0RC0LF_1LG1RF_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0LE_1LF1LE_0LC0RF_1RG1LF_0LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1744_11 : ~halts (TM_from_str "1RB1LC_0LA0LB_1RD0LA_1RG1RE_0RF---_0RC0RF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_1LD0RA_1LG1LE_0LF---_0LC0LF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1744_12 : ~halts (TM_from_str "1RB1LC_0LC0RG_---1LD_1LE1LA_1RF1RA_0RG0RF_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1744_13 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_1RE1LA_1LF1LE_1RC0LE_0RC1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1744_14 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LG_1LF1RE_1RD0RE_---0LA_1LA1LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1744_15 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RB_1LE1RD_0RC0LE_1RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1LB_1RE1LD_0LC0RE_1LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1744_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LA0LG_1RE0LD_0RE0RF_0LA1RE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1744_17 : ~halts (TM_from_str "1RB1LC_1LA1RB_0RD0RE_---1LB_0RF1RC_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0LD0LE_---1RB_0LF1LC_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1744_18 : ~halts (TM_from_str "1RB1LC_1LB1RA_1LA0LD_0RE0LC_1RE0RF_1RA0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1RA0RD_0LE0RC_1LE0LF_1LA0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1744_19 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LG---_1RD0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1744_20 : ~halts (TM_from_str "1RB1LC_1LC1RA_1LD0LC_0RE1RG_0RF1RD_1LA1RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LA_1RD0RC_0LE1LG_0LF1LD_1RA1LE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1744_21 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1RC_1LE0LD_0RF1RA_0RG1RE_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1744_22 : ~halts (TM_from_str "1RB1LC_1RC---_1RD1LA_1LE0RD_0RF1RC_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1LD1RA_1RE0LD_0LF1LC_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1744_23 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1LE_0LA1LE_0LG1LF_0RF1LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1744_24 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD0RF_---0LE_1LB0LE_1RG0RC_0LA1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F C [1] [0] [0;1] [1;1] 5000%N. Qed.
