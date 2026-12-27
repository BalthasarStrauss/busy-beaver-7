(* BEC7_521.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 521) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_521_00 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD1LC_1LE0LD_1RF1LG_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_521_01 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF1LD_1RC0LE_1LC0LD_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_521_02 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LD1RD_1RA1LB_0LF1LG_0LC---_1RA1LD") c0.
Proof. solve_bec7_vm 1000%N 0%nat B A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_521_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LE0LD_0LE0LF_1RF0RF_1LB1LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_521_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0LD_1RD0LE_---1LF_0LC1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_521_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE0RG_1LF1RC_1LC0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE0LG_1RF1LC_1RC0RF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_521_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE1LC_1LF1RE_1LG0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE1RC_1RF1LE_1RG0RA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_521_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG1LD_0LE---_0LF0LE_0RB0LA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_521_08 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE1LD_0LB0LB_1RA1LG_0LD0RA_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=3 qL=- d1=011 *)
Lemma bec7_521_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF0LD_1LE0RB_0LC---_1RD0LB_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RF0RD_1RE0LB_0RC---_1LD0RB_1RA0RB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 3%nat A D (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_521_10 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1LE_0LG0LC_1RF0LE_0RF0RC_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_521_11 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LD0RG_1LD0LE_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_521_12 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LC1LD_1LF1LE_0LB---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_521_13 : ~halts (TM_from_str "1RB0RA_1RC1LE_0LD0RA_1LA1LD_1LB1RF_1LG0LF_1LB---") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_521_14 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD1RA_1LE0LB_1RF---_1RG0LD_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_521_15 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0RA_1RB0LE_0LG1LC_1LB0RD_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_521_16 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD1LD_1RG1LE_1LD0LF_1LD0LC_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_521_17 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LA1LD_1LE---_0LB0LF_1LG0LF_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_521_18 : ~halts (TM_from_str "1RB0RB_1LB0LC_1RD1LC_1RA0RE_1RF0LG_0RF0LA_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_521_19 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LD1LB_0RE0LD_0LF1RF_0RB1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1RD1RB_0LE0RD_0RF1LF_0LB1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_521_20 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE0LE_0RG1RF_0RD0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE0RE_0LG1LF_0LD0LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_521_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE1LC_---0RF_1RB0RG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE1RC_---0LF_1LB0LG_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_521_22 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LE_0LA0LC_1RC1LF_0LG1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=001 *)
Lemma bec7_521_23 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RA_1LE0LD_1RB1LF_0LG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LA_1RE0RD_1LB1RF_0RG0RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_521_24 : ~halts (TM_from_str "1RB0RC_0LA0LE_1LD1RC_1LE1RG_1RF0LB_---0RC_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1RD1LC_1RE1LG_1LF0RB_---0LC_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
