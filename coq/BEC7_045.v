(* BEC7_045.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 45) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_045_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1LE_1LE1LG_0LG1LF_0RG---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_045_01 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RC0RD_0LE1LA_1LD0LF_1LG---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_045_02 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RD0LB_0LE0RD_1LF1LG_0LG---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_045_03 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LC1LD_1RA1RE_0RG1LF_1LC0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RC1RD_1LA1LE_0LG1RF_1RC0LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_045_04 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_1LE0LG_1RF0LE_0RF0RB_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_045_05 : ~halts (TM_from_str "1RB1LA_1LC1RC_---1RD_0RA0LE_0LG1LF_1LA1LD_1LF0RD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D B (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;0;1] [1;1;0;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_045_06 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RD1LC_0RE1RD_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0LD1RC_0LE1LD_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1110 *)
Lemma bec7_045_07 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD1RB_0RE---_0LF1RB_0LG1LB_1LA1LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat G C (@nil Sym) (@nil Sym) [1;1;0;0] [1;1;1;0] [0;0;1;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_045_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RB_1LG0LF_1LE---_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_045_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1LF1LD_1RF1RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_045_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RG_0LE0LC_1LF0LD_1RA1LD_---1LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_045_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LF0LF_0RC1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_045_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA0LE_0RF0RE_0LG0RD_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_045_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1RA1LE_0LG0LF_1LD---_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_045_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_---1LE_1LG0LF_1RG1LF_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_045_15 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD1RC_1RE0RC_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD1LC_1LE0LC_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_045_16 : ~halts (TM_from_str "1RB1LB_0LC0RB_1RA1LD_0RA0LE_1LG0LF_---1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_045_17 : ~halts (TM_from_str "1RB1LB_1RC0LA_0LD0RE_0RF1RE_1RD---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_0RD0LE_0LF1LE_1LD---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_045_18 : ~halts (TM_from_str "1RB1LB_1RC1RG_1LD0RB_1RF0LE_0LD1LC_---1LG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LG_1RD0LB_1LF0RE_0RD1RC_---1RG_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_045_19 : ~halts (TM_from_str "1RB1LC_0LA1RA_1RD0LE_0LF1LE_---0LD_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_045_20 : ~halts (TM_from_str "1RB1LC_0LC1LB_0LA0RD_1LE---_1RF0RE_0LB1LG_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_045_21 : ~halts (TM_from_str "1RB1LC_0LC1LB_0LA1RD_1LE---_1RF1LE_1RG0RF_0LB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_045_22 : ~halts (TM_from_str "1RB1LC_0RC1RD_0LC1LA_1LE0RE_1RF1RE_1LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LD_0RC1RA_1RE0LE_1LF1LE_1RG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_045_23 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LD_1RE1LD_---1LF_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_045_24 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD1LG_0RB1LD_1RF0LE_0RF1RB_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
