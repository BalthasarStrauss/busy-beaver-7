(* BEC7_252.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 252) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_252_00 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE1RD_1RF0LG_1LA1LD_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_252_01 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_0RF0LE_1LA1RC_1LG1RF_1LC0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_252_02 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_0LD0LF_1LB0LG_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_252_03 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1RF0LE_0LD1LE_0RC1RG_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1LG_0LA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_252_04 : ~halts (TM_from_str "1RB0LA_0LC---_---1LD_1RE0RF_1RG1RF_0RD0LG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_---1RD_1LE0LF_1LG1LF_0LD0RG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_252_05 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LC_0RE0RB_1LA1RE_1RG0LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD1RC_0LE0LB_1RA1LE_1LG0RD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_252_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RD_1LA0LE_1RF0RA_1RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LD_1RA0RE_1LF0LA_1LG---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_252_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_0RA1RF_1RB0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_0LA1LF_1LB0LD_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_252_08 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RF_0LF0RE_1RE1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LF_0RF0LE_1LE1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_252_09 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RD_1RB0RF_1RG0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LD_1LB0LF_1LG0LD_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_252_10 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1RF0RG_0RC1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1LF0LG_0LC1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_252_11 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1RG0RD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1LG0LD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_252_12 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RE0LD_0LC0RA_0RF0RF_1RG---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LE0RD_0RC0LA_0LF0LF_1LG---_1RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_252_13 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LF0RD_---1LE_1LA1RE_1RD1RG_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1RF0LD_---1RE_1RA1LE_1LD1LG_0LC0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_252_14 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_---0RC_1RF0RE_1RG0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_---0LC_1LF0LE_1LG0LG_0RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_252_15 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LF0RD_1LE1RD_---1LA_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_252_16 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD0LC_1LB0RE_1RF0RG_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD0RC_1RB0LE_1LF0LG_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_252_17 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD1LG_0RE1RA_0LA0LF_1LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_252_18 : ~halts (TM_from_str "1RB0LC_1LA0LG_1LD0RE_1RA---_0RF0RC_1LG1RE_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RG_1RD0LE_1LA---_0LF0LC_1RG1LE_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_252_19 : ~halts (TM_from_str "1RB0LC_1LC---_1RD1LC_1LG0LE_1RF1LE_0RD0RF_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_252_20 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LG1LD_0RB1RE_0RF0RE_1RD---_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0RG1RD_0LB1LE_0LF0LE_1LD---_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_252_21 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LD1LC_1RB1LG_0LF0RE_0RD---_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_252_22 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LE1RA_1LA0RE_1LD0LG_0RB1LA_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_252_23 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RE1LA_---1LB_1RF0LE_0RF0RG_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_252_24 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1LD_0LC1LE_1RF0LE_0RF0RG_1RD1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
