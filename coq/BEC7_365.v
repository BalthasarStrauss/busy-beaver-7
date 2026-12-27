(* BEC7_365.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 365) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_365_00 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1RE0LF_1RF1LG_---1LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_365_01 : ~halts (TM_from_str "1RB1LC_0LA1RC_0LD0RG_1LE---_1LF0LG_1RB0LF_0RC0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_365_02 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD0LC_1LE0LA_1RF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_365_03 : ~halts (TM_from_str "1RB1LC_0LB1LA_0RD1RG_1RF1RE_---0RC_0LC1RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RA_0LD1LG_1LF1LE_---0LC_0RC1LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_365_04 : ~halts (TM_from_str "1RB1LC_0LC1RF_0LA1RD_1RE---_0LE1LB_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_365_05 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LC_1LG1RE_1RF0RE_0LB1RE_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_365_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LG_1LE---_1RF0LE_0RF0RB_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_365_07 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_0RF1RE_---0RD_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_0LF1LE_---0LD_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_365_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LD_1RE1LD_---0LF_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_365_09 : ~halts (TM_from_str "1RB1LC_1LC1RA_0RD0LC_1LB1RE_---0RF_1RB0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LA_0LD0RC_1RB1LE_---0LF_1LB0LG_1LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_365_10 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD0RF_1LE1LA_0RF---_0RC1RB_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_365_11 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1LE_0LA1LE_0LG1LF_1RB1LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_365_12 : ~halts (TM_from_str "1RB1LC_1RC1RB_0RD1LA_0RE1RG_1LF0RE_0LF0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_0LD1RA_0LE1LG_1RF0LE_0RF0RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_365_13 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RE_1RE1LG_0RC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_365_14 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_1LF0RE_0RG---_1LB0LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_365_15 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD---_1LE0RE_1LA0LF_0LE0LB_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_365_16 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LD0LC_1LE0RE_1RF1RB_---0RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_1RD0RC_1RE0LE_1LF1LB_---0LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_365_17 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LG0LD_1LE1LD_1RF0LE_0RF0RB_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_365_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LF1LC_1RB1LE_0RG1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_365_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF0LG_0RG0RE_1LC1LA") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_365_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1LB0LF_1LG1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_365_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1LF0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_365_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1LF0LG_1LB1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_365_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1LF0LG_1LA0RA_---1LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_365_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RG0LE_1RF0LG_0LA1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.
