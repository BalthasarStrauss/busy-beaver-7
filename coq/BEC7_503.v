(* BEC7_503.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 503) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_503_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_503_01 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB0RE_1LE1RA_---1LG_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_503_02 : ~halts (TM_from_str "1RB0LF_1RC1LG_0LD0RC_0LA0RE_1RD0LA_1RG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_503_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD0RG_1LE0RD_0LE0LF_1LA0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD0LG_1RE0LD_0RE0RF_1RA0LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_503_04 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA1LD_0RB1LF_0RB1RA_1LC---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_503_05 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RF0LD_1LE1LF_0RB---_1RA1LB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_503_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE0LD_1LB0RA_1LA---_0RB1RA_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_503_07 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1LC_0LE---_1RF0LE_0RF1LA_0LE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_503_08 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RE0LD_1LB0LD_0RA0RF_1RC1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LE0RD_1RB0RD_0LA0LF_1LC1LC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_503_09 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LA0LD_0LE1LD_1RF1LE_0RB0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_503_10 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LD0LC_1RE0LG_1RA1RF_0RE---_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1RD0RC_1LE0RG_1LA1LF_0LE---_0RE1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_503_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0RC_1LA0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_503_12 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0LC_1LB1LF_0LA1RA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_503_13 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD1RA_0LE---_1LF0LE_1LG1LE_0RC1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_503_14 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1LE---_1RA1LE_0LG0RE_0RB1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_503_15 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC1LG_1RA1LE_---0RE_0RG0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_503_16 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LE1LD_1LC---_1RF0LE_0LG1RA_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_503_17 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RE1LF_---1RA_0RF0LG_1LC0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_503_18 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1RC1LC_0RB0LF_0LG0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_503_19 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LD1LB_1RA---_1LF1LF_0LG1LE_0RD0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_503_20 : ~halts (TM_from_str "1RB0RA_0LC1RG_---1LD_0LE0RC_1LF0LC_1LG0LA_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_503_21 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0RE_1LE0LD_1RF1LC_1RA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_503_22 : ~halts (TM_from_str "1RB0RA_0RC1LB_0LD0RG_1LE0LC_1RF1LC_1RA1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_503_23 : ~halts (TM_from_str "1RB0RA_0RC1LG_0LD1LE_1LE---_0LF0LC_1RA1LD_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_503_24 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD0RE_1LE0LD_1LF1LC_1RA1LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
