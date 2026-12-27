(* BEC7_1063.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1063) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1063_00 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_0LG0RD_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_0RG0LD_1RA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1063_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RE_0RA1RF_1RB1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LE_0LA1LF_1LB1LG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1063_02 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0LF_1RB0RF_0RG---_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0RF_1LB0LF_0LG---_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1063_03 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RE_1RB1LF_---1RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LE_1LB1RF_---1LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1063_04 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1RB0LB_0RG0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1LB0RB_0LG0RD_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1063_05 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0RE_1LA0RA_---0RF_0LB0LD_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0LE_1RA0LA_---0LF_0RB0RD_0LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1063_06 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RE0LD_0LC0RB_0RF1RB_1RG---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LE0RD_0RC0LB_0LF1LB_1LG---_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1063_07 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LE0LD_1LA---_1RG0RF_0RG0RF_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_0RE0RD_1RA---_1LG0LF_0LG0LF_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1063_08 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RG1LA_---1RE_1RF0RE_1RC0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LG1RA_---1LE_1LF0LE_1LC0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1063_09 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_1LA1RD_0RF1RG_---0RB_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_1RA1LD_0LF1LG_---0LB_1RD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1063_10 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA1LC_1RG0RE_1LA1RF_1RE0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA1RC_1LG0LE_1RA1LF_1LE0LD_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1063_11 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RD_1RE1RD_1LF0RE_0LF0LG_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LD_1LE1LD_1RF0LE_0RF0RG_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1063_12 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0LE_0RC1LA_1RF0RD_1RG---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD0RE_0LC1RA_1LF0LD_1LG---_1RE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1063_13 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD---_1LE0LD_0RF1RE_1LG0RE_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD---_1RE0RD_0LF1LE_1RG0LE_1RA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1063_14 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RE1LD_1LC0LF_1RA0RB_---0LG_1LB1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1063_15 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LD0RC_1RE1LE_1RC0LF_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1063_16 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0LF_1LA1LE_---1RB_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1063_17 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RD_1RE1RD_0RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LD_1LE1LD_0LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1063_18 : ~halts (TM_from_str "1RB0LB_1RC1RD_0RD---_1LE0RB_1LF1RE_0RG0LF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LD_0LD---_1RE0LB_1RF1LE_0LG0RF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1063_19 : ~halts (TM_from_str "1RB0LC_0LB1LA_0RD1RG_1RE1RF_---0RF_1LC1RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB1RA_0LD1LG_1LE1LF_---0LF_1RC1LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1063_20 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1LC_0RF1RE_1RB0LG_0LE0RD_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1063_21 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA0LC_1RG0RE_1RD1RF_0RD---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RA0RC_1LG0LE_1LD1LF_0LD---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1063_22 : ~halts (TM_from_str "1RB0LC_1LA1RB_1RD1LF_1RE0LD_0RE0RB_0LG1LC_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1063_23 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LD0LF_1RE0RG_1RB0RD_1LC0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RD0RF_1LE0LG_1LB0LD_1RC0RF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1063_24 : ~halts (TM_from_str "1RB0LC_1LC---_1LD0LB_1RE1LC_0RF0RE_1LG1LD_0LF1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
