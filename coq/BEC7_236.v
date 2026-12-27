(* BEC7_236.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 236) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_236_00 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE1LE_1LF1RG_1LA1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE1RE_1RF1LG_1RA1LF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_236_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0RC_1RB1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0LC_1LB1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_236_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_0RG0LC_1RF---_1LG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LE1RA_0LG0RC_1LF---_1RG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_236_03 : ~halts (TM_from_str "1RB0LA_1LC1LE_1LD1LC_1LA0RE_---0RF_1LA1RG_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RE_1RD1RC_1RA0LE_---0LF_1RA1LG_1LF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_236_04 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LD0RC_0RA0LE_---1LF_1LG0LF_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_236_05 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD1LE_0RF1LA_1LC0RE_1RB0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD1RE_0LF1RA_1RC0LE_1LB0LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_236_06 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD1RG_1LB1RE_1LF0RE_0LF0RC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD1LG_1RB1LE_1RF0LE_0RF0LC_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_236_07 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0LF_1LA0LE_---1RA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_236_08 : ~halts (TM_from_str "1RB0LB_1RC1LG_0LD0RE_0LE1LD_0LF0RE_1RA---_1LB1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat G E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_236_09 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_0RF1LE_1RC0LE_0RG1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_0LF1RE_1LC0RE_0LG1LA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_236_10 : ~halts (TM_from_str "1RB0LC_0LA0RG_1LD1LF_1RE---_1RG1LF_1LE0LF_0RA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_236_11 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1LD_1LA1LF_0RG1RA_0LA---_1LF0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C E G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_236_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LG_0LE1LG_1RF---_1RB0RB_1RC1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_236_13 : ~halts (TM_from_str "1RB0LC_1RC---_0LD0LF_1LE1LA_0RC0LD_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_236_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RG_1RE1LE_0LE1LA_0RB0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD0LG_1LE1RE_0RE1RA_0LB0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_236_15 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LG_1RE1LA_1RF1LE_0LD0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_236_16 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RF0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LF0LA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_236_17 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LD1RF_---0LE_1LA0LF_1RG0RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1LC_1RD1LF_---0RE_1RA0RF_1LG0LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B E [0;1] [0;1] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_236_18 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA1LB_1LE---_0LF0LD_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_236_19 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RC1LB_1LE---_1RF1RG_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_236_20 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LD1LC_1RA1LE_0LG1LF_1RC0LD_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_236_21 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LD1LC_1RA1LE_1RD1LF_1RC0LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_236_22 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1LD_1LA1LD_0RB1RE_1LG0LA_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_236_23 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LA1RC_1LE1LD_0LF---_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_236_24 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_0RF1LE_1LA---_1LB0LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
