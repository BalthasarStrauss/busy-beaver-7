(* BEC7_581.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 581) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_581_00 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RB1LD_1LE1RD_1RD1LF_---0LA_1LA1RG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_581_01 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD1LB_1RB0RE_1RC0RD_1RF0LA_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_581_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LF1LA_0RB1LE_1RB0LC_0LE---_1LA0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_581_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1LB0RC_1RD---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_581_04 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1LC_1LE---_1RF1LE_1RB0RF_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_581_05 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RE0LD_1LB0LD_---0RF_0LG1RC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LE0RD_1RB0RD_---0LF_0RG1LC_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_581_06 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0LE_0RE0LD_1RF1RA_1LA0LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0RE_0LE0RD_1LF1LA_1RA0RC_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_581_07 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0LE_0RC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_581_08 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD0LC_1LE1RA_0LB0RG_1LC1LE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LF_0LD0RC_1RE1LA_0RB0LG_1RC1RE_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_581_09 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_0LG1RB_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_581_10 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD1LB_1LE---_1LG0LF_1LD0LF_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_581_11 : ~halts (TM_from_str "1RB0RA_0LC0RB_1RA1LD_1RE0LF_1LG1LF_---0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_581_12 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1RD1LE_0LG1LF_0LE---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_581_13 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_1RB0LF_1RB0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_581_14 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_0LC0LB_1RA1LE_0LF0LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_581_15 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LG1LD_1RC0LE_1LF0LC_1RA1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_581_16 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD1RD_1RE0RG_1LF0RA_0LB1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD1LD_1LE0LG_1RF0LA_0RB1RB_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_581_17 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD0LE_1LC0LF_1RB1LE_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_581_18 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LG_1LE0LD_1RF1LC_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_581_19 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD---_1LE0LD_1LG1LF_0LD0RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_581_20 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LD_1LE0LG_1LF1LC_1RA1LF_---0LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_581_21 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LD_1LE0LG_1RF1LC_1RA1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_581_22 : ~halts (TM_from_str "1RB0RA_1LB1LC_0LD0RG_1LE0LC_1LF1LC_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_581_23 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RF_1RA1LE_1RG---_0LA1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A G [0;1] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_581_24 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB1LF_1RA1LE_0RG---_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.
