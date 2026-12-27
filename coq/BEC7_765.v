(* BEC7_765.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 765) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_765_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD0RE_1LA1LB_1LF---_1RB0RG_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD0LE_1RA1RB_1RF---_1LB0LG_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_765_01 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RA_1LF---_1RC0LF_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD1LE_1RA0LA_1RF---_1LC0RF_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_765_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_0LF0RC_1RG1RF_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_0RF0LC_1LG1LF_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=11 *)
Lemma bec7_765_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF0RC_1RB1RF_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF0LC_1LB1LF_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_765_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RE1LD_0LC0LG_1RE0RF_1LA1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0LE1RD_0RC0RG_1LE0LF_1RA1LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_765_05 : ~halts (TM_from_str "1RB0LA_1LC1LD_0LA1LA_1RG1RE_---0RF_0RG1RD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_0RA1RA_1LG1LE_---0LF_0LG1LD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_765_06 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA0RD_0RC0LE_1LF1RD_0RB1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1RA0LD_0LC0RE_1RF1LD_0LB1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_765_07 : ~halts (TM_from_str "1RB0LB_1LC0RA_0LC0LD_1LE1LG_1RF1LE_1LG0RF_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_765_08 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD0RC_1LD0LE_1LB1LF_0RA0LG_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_765_09 : ~halts (TM_from_str "1RB0LC_0LA1RE_0LD1LF_1LA1LD_1LA0RE_1RD0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_765_10 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RC_0LD1LA_1RF1RG_0LA1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0LC_0RD1RA_1LF1LG_0RA1LB_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_765_11 : ~halts (TM_from_str "1RB0LC_0RC1RF_0LD0RC_1LE---_1LG1LA_1LA0RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_765_12 : ~halts (TM_from_str "1RB0LC_1LA0LE_0RD0RF_1LE1RG_0LB1RA_0RD---_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_0LD0LF_1RE1LG_0RB1LA_0LD---_0LD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_765_13 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1LC_1RA1LG_1RF0LE_0RF0RA_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_765_14 : ~halts (TM_from_str "1RB0LC_1LA1RB_1RD1RE_1RC0RB_0RF---_1LG0RE_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LB_1LD1LE_1LC0LB_0LF---_1RG0LE_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_765_15 : ~halts (TM_from_str "1RB0LC_1LC---_0RC0RD_1RF1LE_1LD0LE_1RG1RC_1RA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_765_16 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA1LD_1LA0RG_0RA1RF_---0LB_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA1RD_1RA0LG_0LA1LF_---0RB_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_765_17 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1LF0LE_0RC1LD_1RG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_765_18 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD0RA_1LE1RD_0LF0LE_0RA1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD0LA_1RE1LD_0RF0RE_0LA1RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_765_19 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LE0LD_1LB---_1RF1LE_1LA0RF_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_765_20 : ~halts (TM_from_str "1RB0LD_1LC0RC_0LD1RC_1RG1RE_1LF0RE_0LF1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0RD1LC_1LG1LE_1RF0LE_0RF1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_765_21 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LA0LD_1LA1LF_0RB1RA_1LA0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_765_22 : ~halts (TM_from_str "1RB0LD_1LC1LF_1RD1LC_1RE0RD_0LB0RB_0LG---_0LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_765_23 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_1RA1LE_1LA---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_765_24 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LA0RC_1LE1RD_1LB1LF_0LB---_1LB0RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
