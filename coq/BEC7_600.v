(* BEC7_600.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 600) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_600_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA1LE_0LC0LA_1LG0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_600_01 : ~halts (TM_from_str "1RB0LF_1LC1LD_0LF0RB_1RE1LD_0RB0RE_1LG---_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_600_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_0RE1LC_0LB0RD_1LE0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E D [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_600_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_1RC1LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_600_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LE0RD_1LG0LF_1RE1LA_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_600_05 : ~halts (TM_from_str "1RB0LF_1RC1LG_0LD0RC_1RF1RE_1LA---_0LG1LE_1LB0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_600_06 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1RB_1LE0RD_0LE0LA_---1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD1LB_1RE0LD_0RE0RA_---1RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_600_07 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD0RA_0RF1RE_1RD0RC_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1RC_1LD0LA_0LF1LE_1LD0LC_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_600_08 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RD1LC_1LB0LE_1RF1LE_0RD0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_600_09 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE1LD_1LC0LA_0RB0RD_1RB0RF_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=10 *)
Lemma bec7_600_10 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD1RC_0RE0LA_1LG1RF_0LB---_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD1LC_0LE0RA_1RG1LF_0RB---_0RG1RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat E G G (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_600_11 : ~halts (TM_from_str "1RB0LG_0RC1RD_0LC1LA_1RE0RE_0RF1RE_1LC0RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_0RC1RA_1LE0LE_0LF1LE_1RC0LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_600_12 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_0RE1LF_0LF---_1RA0RG_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_600_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1RD_1LA0LB_0RB1RA_1LD---_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_600_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1RB_0RC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_600_15 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1LC_1RE1LF_1RA0LA_---1LG_0RG0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_600_16 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1RE---_1LF1LE_1RC0LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_600_17 : ~halts (TM_from_str "1RB0RA_0LC0LB_1LE0RD_1RC0LA_1RG1LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_600_18 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0RB_1LF0RC_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_600_19 : ~halts (TM_from_str "1RB0RA_0LC0RG_0LE1LD_1LC---_0RF0LG_1RA1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_600_20 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE1LD_0LC0LB_1RA1LE_0LG0RF_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_600_21 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RA1LD_0LE0LF_0LF---_1RA0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_600_22 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RE1LD_0LC---_1LF1LE_1RG0LF_0LE1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_600_23 : ~halts (TM_from_str "1RB0RA_0LC1RF_---0LD_1LE1LD_1RB0RC_1LC0RG_0RA0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_600_24 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1LG0LF_1RC1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.
