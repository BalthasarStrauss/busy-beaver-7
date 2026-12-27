(* BEC7_560.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 560) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_560_00 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LE1LD_0LB0RE_1RF1LE_1LG0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_560_01 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LF0LD_1RE1LD_0RB0RE_---1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_560_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA1LE_1LF1LF_0RF0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_560_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE0LD_1LA1RF_---0RF_1RD0RF_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE0RD_1RA1LF_---0LF_1LD0LF_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_560_04 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LD1LA_1RE0LD_0RE0RF_1LC1RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_560_05 : ~halts (TM_from_str "1RB0LG_1LC1LD_1LA0LC_1RE1LD_0LF0RE_0RD0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_560_06 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RF0LD_1RE0LC_0LB0RA_1RD---_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LF0RD_1LE0RC_0RB0LA_1LD---_0LC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_560_07 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD0LC_0LE1LC_1RF0RA_1RA0RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD0RC_0RE1RC_1LF0LA_1LA0LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_560_08 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RA_0RE0RB_1LF0RE_0LF0LA_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LA_0LE0LB_1RF0LE_0RF0RA_1RF1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_560_09 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1RB_0RE0LG_1LF0RE_0LF0LA_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1LD1LB_0LE0RG_1RF0LE_0RF0RA_1LE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=001 *)
Lemma bec7_560_10 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD1RA_1LF0LE_0RC0LE_1LE1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD1LA_1RF0RE_0LC0RE_1RE1RA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A E E [1;1] [0;0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_560_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LE_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_560_12 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RF1LE_0LA0LF_1RC---_0LB1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_560_13 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1LF0RD_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_560_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1RF_1LF---_0LA1RD_0RE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_560_15 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE1LF_0RF1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_560_16 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD0RC_0LE1RC_1LA1LE_1LB0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_560_17 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1RB_1LE0LD_1LF1LD_1LA0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1LB_1RE0RD_1RF1RD_1RA0LB_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_560_18 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1LF_0LE---_1RA1LD_1RA1LG_1LF1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_560_19 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RD1LD_0LE---_1LF0LC_1RG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_560_20 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RA1LD_0LE1LC_1RC0LD_0RE0RG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_560_21 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RE_0LF1RF_0LG---_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_560_22 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RF1LD_1LE0LF_1LC1LG_0LD1RA_---1LD") c0.
Proof. solve_bec7_vm 1000%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_560_23 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_0LD0LF_0RE0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_560_24 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF1LD_1RE0LF_1LG0RB_---0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
