(* BEC7_1044.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1044) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1044_00 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD---_1LE0RD_0LE1LA_0RG1RD_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD---_1RE0LD_0RE1RA_0LG1LD_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1044_01 : ~halts (TM_from_str "1RB0LG_0LC---_1LF1LD_1RE0LD_0RE0RC_1LA1LG_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1044_02 : ~halts (TM_from_str "1RB0LG_0LC0LG_0LD1LB_1LE1LB_1LF---_0RA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1044_03 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1LD_1LE0LE_1LF---_1RA0RD_0LF1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1044_04 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_0RE0LF_0RB1LB_1LG---_1LA1RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1044_05 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1RD_0LE1LA_1RF1LD_1LB0RF_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1044_06 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RF_0RE0RG_0LF---_1RC1RF_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0LF_0LE0LG_0RF---_1LC1LF_0RA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1044_07 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RF_1RE0LG_1RF---_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0LF_1LE0RG_1LF---_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1044_08 : ~halts (TM_from_str "1RB0LG_1LC---_0RC0RD_1LF1LE_1RC0LE_1LA1RG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1044_09 : ~halts (TM_from_str "1RB0LG_1LC0LB_1RD1LA_1RE1LD_0LF0RE_0RC1LF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1044_10 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA1LE_1LF1LF_1LC0LA_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1044_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF1LD_0RB1LB_0RC1RA_---0LG_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1044_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1LE1LB_1LA---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1044_13 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD0RC_1RE1RC_1RF0LF_1LA1LE_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1044_14 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1LG_0LE0LD_1RE0RF_1RC0RC_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1RG_0RE0RD_1LE0LF_1LC0LC_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1044_15 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1044_16 : ~halts (TM_from_str "1RB0RA_0LB0LC_1RD0RE_1LE1LG_1LF0LD_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1044_17 : ~halts (TM_from_str "1RB0RA_0LC0RF_0LD1LC_0LE0LD_1RF0LA_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1044_18 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LE0LD_1LB1LD_0LF1LE_1RG---_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1044_19 : ~halts (TM_from_str "1RB0RA_0LC1LC_0LD1LC_1RE1LF_1RA0LA_---1LG_1RC0LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1044_20 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RF1LD_0LE1LG_0LB1LF_1RA1LF_---1LC") c0.
Proof. solve_bec7_vm 1000%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1044_21 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1RE1RB_0LF1LB_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1044_22 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LD1LB_0LE0LG_1RA1LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1044_23 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LE1LD_1RC0LE_1LF0LC_1RA1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1044_24 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1RF_1LD1LE_1RC0LE_0LG1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
