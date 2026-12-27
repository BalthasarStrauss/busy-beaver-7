(* BEC7_105.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 105) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_105_00 : ~halts (TM_from_str "1RB1LC_0LC1LE_0LA1RD_1LE---_1RF1LE_1RG0RF_0LG1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_105_01 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_1LF1RB_1LG0LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_105_02 : ~halts (TM_from_str "1RB1LC_0RC1RA_1RD0LA_1LE1RG_0LF0LE_---1LA_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1LD0RA_1RE1LG_0RF0RE_---1RA_1LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_105_03 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD0LE_0LE---_1RA1LF_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_105_04 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LC_0RA1LG_1LD0RF_0RE---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RC_0LA1RG_1RD0LF_0LE---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_105_05 : ~halts (TM_from_str "1RB1LC_1LC0LB_1RE0RD_1LB1RD_1LA1RF_0RG1RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RB_1LE0LD_1RB1LD_1RA1LF_0LG1LE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_105_06 : ~halts (TM_from_str "1RB1LC_1RC1LB_0LD0RC_0RB1LE_0LF0RA_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_105_07 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LA---_1LE1RD_1RA0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_1RA---_1RE1LD_1LA0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_105_08 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD---_1LE0RE_1LA0LF_0LE1RD_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_105_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_0LF1LC_1LB0RD_1LE---_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_105_10 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RE_1LG1LC_0RC0LF_1LB0LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_105_11 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RE_1LA1LC_0RC1RF_0LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_105_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LF1LC_1RB1LE_1RB1LG_0LA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_105_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LF_1LA1RE_0LC1RG_1LE1LA_---0LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_105_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RC_1LA0RE_1LG0LF_1RF1LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_105_15 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_1LA1LE_1RF0LE_0RF0LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_105_16 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA---_1LF0RE_1RD0RE_0RB0LG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA---_1RF0LE_1LD0LE_0LB0RG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_105_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0RE_1LA1RF_1LG0LE_1LA0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_105_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RD_1LF0RF_0LG---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_105_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RA0LE_1LF1LG_1RB0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_105_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0RE_0LF1LE_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_105_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RF0LE_1LA0LF_1LG1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_105_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0RD0RC_1RE0LF_1LA1RE_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_105_23 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0LE0RA_0LF1RG_1RA---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_105_24 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA---_1RG1RE_1LF0RE_0LF0LD_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA---_1LG1LE_1RF0LE_0RF0RD_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
