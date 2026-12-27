(* BEC7_1966.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1966) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1966_00 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LF1LA_1RE0LD_0RE0RB_1RB1LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1966_01 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1LC_0LE---_1RF0LE_0RF1LA_1RD1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1966_02 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD1LC_0LE---_1RF0LE_0RF1RB_0RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1966_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0LB_1LC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1966_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1966_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RF1LE_---0LA_0LA0RG_1LD1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1966_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0LE_1LA1RB_1RF1LE_0RC0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1966_07 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE1LB_0LF1LD_0LA1LE_0RA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1966_08 : ~halts (TM_from_str "1RB0RA_0LB0RC_1RD---_0LE0LG_1LF1LD_1LC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1966_09 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1LC_1RE1LE_1RA1LF_1RC0LG_---0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1966_10 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD1LD_1RE---_1LG1LF_0LB0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1966_11 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RE1LD_1LC0LF_---1RA_0LD1RD_1RB0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1966_12 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RD0LD_1RA0LE_1RF1LF_1RG1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1966_13 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1RD1LB_0LF1RG_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_1966_14 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LF1LD_0LE1LC_1RC---_1RG0LF_0LD1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1966_15 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LE1LD_0LE0LG_1LF0LA_1RA1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_1966_16 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LF1LD_0LE0LG_1RC0LA_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1966_17 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_0LF0RD_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1966_18 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC0LF_0RB1RF_1RC0LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1966_19 : ~halts (TM_from_str "1RB0RA_0LC1RD_1RA1LD_1LE1LF_0LB---_0LG1LF_1RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1966_20 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RD1LB_1LE1RA_0LF0LF_1LC1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1966_21 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1LG0LF_1RC0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1966_22 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD---_0RE0LA_1RF0RC_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD---_0LE0RA_1LF0LC_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1966_23 : ~halts (TM_from_str "1RB0RA_0RC1RB_0LD1LE_1LE---_1LF0LC_1RG0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1966_24 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RD0LC_1RE1RG_1LF1RF_0RB0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RD_0LD0RC_1LE1LG_1RF1LF_0LB0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
