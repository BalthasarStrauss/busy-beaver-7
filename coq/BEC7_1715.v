(* BEC7_1715.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1715) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1715_00 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0RC_1RG1RF_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0LC_1LG1LF_1RC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1715_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RC_0RG1RF_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LC_0LG1LF_0RA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1715_02 : ~halts (TM_from_str "1RB0LA_1RC1LG_0RD0RC_0LE0RE_0LF---_0RA0LB_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1715_03 : ~halts (TM_from_str "1RB0LA_1RC1RE_0RD1RC_1LE1RE_1LA0RF_0RE0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LE_0LD1LC_1RE1LE_1RA0LF_0LE0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1715_04 : ~halts (TM_from_str "1RB0LB_1LC0RA_0LC1LD_0LE0LG_1RF0LE_0RF0RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1715_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_0LC0LG_1RF---_1RB0RC_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LE0RD_0RC0RG_1LF---_1LB0LC_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1715_06 : ~halts (TM_from_str "1RB0LB_1LC1RA_0LA0LD_0RE0LC_0RF---_1RA0RG_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LA_0RA0RD_0LE0RC_0LF---_1LA0LG_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D A [1;0] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1715_07 : ~halts (TM_from_str "1RB0LB_1LC1RB_1LD0LC_0RE1RA_1RG1RF_0RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LB_1RD0RC_0LE1LA_1LG1LF_0LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1715_08 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD---_0RE0RA_1LF0RD_0LG1LA_0LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD---_0LE0LA_1RF0LD_0RG1RA_0RF1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1715_09 : ~halts (TM_from_str "1RB0LC_0LB1LA_1RD1RG_1RE1RF_---0RF_1LC0RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB1RA_1LD1LG_1LE1LF_---0LF_1RC0LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1715_10 : ~halts (TM_from_str "1RB0LC_0LC---_1LE0LD_1RE1LC_1RF1LA_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1715_11 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD0RC_1LE---_1LF0RF_1LA1LF_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1715_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LA_0LD0RE_1RF---_1RG0RD_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RA_0RD0LE_1LF---_1LG0LD_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1715_13 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0RC_1LB1RG_1RD0LF_0LE---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1715_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0RD_1LB1RE_1LB1RG_0RB1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0LD_1RB1LE_1RB1LG_0LB1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1715_15 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RG_1LA1LE_0LE0RF_1LD1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LG_1RA1RE_0RE0LF_1RD1RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1715_16 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0LD_1LA1LD_0RB1RA_1LG---_1RC0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1715_17 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_1LE1LA_1LF---_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1715_18 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LD0LC_1RE1LA_1RF0RE_---0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_1RD0RC_1LE1RA_1LF0LE_---0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1715_19 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD---_1LE0RB_1LF1RE_1LG0LF_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LD_0LD---_1RE0LB_1RF1LE_1RG0RF_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1715_20 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_0RG---_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_0LG---_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1715_21 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB0LG_1LA0RB_0RB1RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1715_22 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA1RF_1LD0LE_1RD0LB_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA1LF_1RD0RE_1LD0RB_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1715_23 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1LC0LF_1LG---_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1715_24 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1LG0LF_1LE---_0RC1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
