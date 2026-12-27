(* BEC7_1877.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1877) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1877_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1RE_1LA0LG_1LE0LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1877_01 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1LB_0LF---_1LG1LC_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1877_02 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD0LC_1RE1RA_1LA---_1LC1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD0RC_1LE1LA_1RA---_1RC1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1877_03 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD1LA_1RE1LD_0LC0RE_1LG0LB_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1877_04 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RF1RD_1RE---_1RF1RC_1LA0RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_1LF1LD_1LE---_1LF1LC_1RA0LE_0RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1877_05 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD1LC_0RD1LE_1RB0LA_1RB0RF_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1877_06 : ~halts (TM_from_str "1RB0LG_0RC0LB_1LD1RE_1LB1RD_---0RF_1RC1RA_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RB_1RD1LE_1RB1LD_---0LF_1LC1LA_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1877_07 : ~halts (TM_from_str "1RB0LG_1LC0LE_---1LD_1LA0RF_1RF1RA_1RD0RB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RE_---1RD_1RA0LF_1LF1LA_1LD0LB_0RA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1877_08 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_1LB1RC_0RA0RF_1RA0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_1RB1LC_0LA0LF_1LA0RB_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D B [0] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1877_09 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RE1LD_1LC1LF_1RA0RE_0LB---_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1877_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RC1LD_1LE1LB_1RD---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1877_11 : ~halts (TM_from_str "1RB0LG_1LC1LE_---1LD_1LA0RB_1RF0LE_0RF1RB_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1877_12 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RE0LD_1LB0LD_0RA0RF_0RA1RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LE0RD_1RB0RD_0LA0LF_0LA1LC_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1877_13 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LD1LE_0LA0LF_0RE1LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1877_14 : ~halts (TM_from_str "1RB0LG_1RC1LF_0LD0RG_0LF1LE_---1LC_1LB1RA_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1877_15 : ~halts (TM_from_str "1RB0LG_1RC1RC_1LD0RD_0RE1RD_1LF0RE_0LF1LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LC_1RD0LD_0LE1LD_1RF0LE_0RF1RA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1877_16 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LG_1LF0LG_1RA1LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1877_17 : ~halts (TM_from_str "1RB0RA_0LC0LD_1RE1LD_0LB0RG_1LE1LF_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1877_18 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1LE---_1RA1LE_1RG0RE_0LG0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1877_19 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_1LE1LF_1RD---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1877_20 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0LC0LB_1LF---_1RA1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1877_21 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LF1LD_0LE---_1RA1RF_1LG0LC_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1877_22 : ~halts (TM_from_str "1RB0RA_0LC0RB_1LG1LD_1RE0LF_---1RF_1LC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1877_23 : ~halts (TM_from_str "1RB0RA_0LC0RG_0LE0LD_1LC0LE_0LF---_1RG1LG_1LF0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1877_24 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE0LD_1RE1LE_1RA0LF_1LD0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
