(* BEC7_1492.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1492) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1492_00 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LD0RB_0LE0RG_1LF---_1LA1LF_0RD0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1492_01 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RE_1LA0RE_1RG1RF_0LC0RD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LE_1RA0LE_1LG1LF_0RC0LD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1492_02 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD0RF_1LE0LG_0RC0LD_1LA1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD0LF_1RE0RG_0LC0RD_1RA1LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1492_03 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD0RG_1LE1RE_0RB0LD_1LA1RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD0LG_1RE1LE_0LB0RD_1RA1LF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1492_04 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0LC_1RE1LC_1RF0RE_1LA0RB_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=01 d1=11 *)
Lemma bec7_1492_05 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD0RC_1LE1RB_---1LF_0LF1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1LD0LC_1RE1LB_---1RF_0RF1LG_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F A [0;1] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1492_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RF_1RE1LA_1LD0RA_---1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LF_1LE1RA_1RD0LA_---1LG_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1492_07 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RE_1RB1RF_1LB0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LE_1LB1LF_1RB0LD_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1492_08 : ~halts (TM_from_str "1RB0LA_1LB0LC_1LA0RD_0RE1RD_1LC1RF_1RG0RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0RC_1RA0LD_0LE1LD_1RC1LF_1LG0LC_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1492_09 : ~halts (TM_from_str "1RB0LA_1LB1LC_0RD0LF_1RE1RD_1LF0RG_---1LA_0RG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0LD0RF_1LE1LD_1RF0LG_---1RA_0LG1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1492_10 : ~halts (TM_from_str "1RB0LA_1LB1LC_0RD1RG_1RF1RE_---0RC_1LA0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0LD1LG_1LF1LE_---0LC_1RA0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1492_11 : ~halts (TM_from_str "1RB0LA_1LC0RB_1LD1LA_1RE---_0LC0RF_1RE1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_1RD1RA_1LE---_0RC0LF_1LE1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1492_12 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RD_1RF0RG_0LC0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LD_1LF0LG_0RC0LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1492_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1LF0RC_---1RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1RF0LC_---1LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1492_14 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RE1LD_1RE0LC_1RG0RF_1LA1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_0LE1RD_1LE0RC_1LG0LF_1RA1LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_1492_15 : ~halts (TM_from_str "1RB0LA_1RC1LF_0RD1RF_0LE0RF_1LA0RA_1LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RF_0LD1LF_0RE0LF_1RA0LA_1RE1RG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1492_16 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD1RC_1LE1RE_1LA0RF_0RE0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD1LC_1RE1LE_1RA0LF_0LE0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1492_17 : ~halts (TM_from_str "1RB0LB_0LC1LD_1LD0LB_1LA0RE_1RD1RF_1RD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RD_1RD0RB_1RA0LE_1LD1LF_1LD1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1492_18 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1LG_0LE0RD_0LA1LA_---1LG_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1492_19 : ~halts (TM_from_str "1RB0LB_1LC0LD_0RD0LC_1RE1RF_1LA1RC_1RG---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_0LD0RC_1LE1LF_1RA1LC_1LG---_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1492_20 : ~halts (TM_from_str "1RB0LB_1LC0LG_---0LD_1RE0RD_1LF1RD_1LA0LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RG_---0RD_1LE0LD_1RF1LD_1RA0RF_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F A [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1492_21 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LE1LD_1RA---_1RF0LE_0RF0RG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1492_22 : ~halts (TM_from_str "1RB0LB_1LC1LB_1LE1RD_1LA1RD_1RF---_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1492_23 : ~halts (TM_from_str "1RB0LB_1RC0LB_1RD0RC_1LE1RG_0LA1LF_0LD1LE_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1492_24 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RA_1LE1RD_0RF0LE_0LD1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LA_1RE1LD_0LF0RE_0RD1RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
