(* BEC7_1548.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1548) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1548_00 : ~halts (TM_from_str "1RB0LG_0RC1RC_1RD0RB_1LE1LD_1LA0LF_1RG1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1548_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE1LD_1RC1LB_1RD---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1548_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA1LD_1LE1LB_1RD---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1548_03 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RD1LB_1RA0RD_1LF0LG_1RE0LA_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1548_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_1RE1LF_1LF1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1548_05 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD0RD_0RE1RD_1LF0RE_0LF1LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LC_1LD0LD_0LE1LD_1RF0LE_0RF1RA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1548_06 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD1RA_0LE0RE_1RC0LF_1LG---_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1548_07 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RD1LB_0LE0RF_1LF1LG_1RA1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1548_08 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LB_1RA1LG_---0RE_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1548_09 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LB_1RA1RG_---0RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1548_10 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_1LB0LE_1LF0LF_1RA1LE_---1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1548_11 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LG_1LF0LD_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1548_12 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE---_0RB0LC_1RG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1548_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD1LD_0LE---_1RF0LG_1RA1LF_1LE1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1548_14 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RG1LD_1RE0LF_---1RF_1LC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1548_15 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE1LD_0RB1LF_1RA0LG_0RF0LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1548_16 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1RD1LB_0LF1LB_0LG---_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1548_17 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0LD_1LE1RF_1RD1LB_1LG0LF_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1548_18 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD0RB_0LE0LG_1LF1LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1548_19 : ~halts (TM_from_str "1RB0RA_0LC1RA_1RB1LD_1LE0LF_0LF0LD_1LC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1548_20 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LE1LD_0LC0LG_1LF0LD_1RA1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1548_21 : ~halts (TM_from_str "1RB0RA_0RC---_1RD0RB_1RE0LA_1LF1RE_0LG0LF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC---_1LD0LB_1LE0RA_1RF1LE_0RG0RF_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1548_22 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1LE---_1RG1LF_1RE0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1548_23 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD1RD_1RE0RG_1LF0RA_0LB1LB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD1LD_1LE0LG_1RF0LA_0RB1RB_---1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1548_24 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0LF_1RF---_0RF1LG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.
