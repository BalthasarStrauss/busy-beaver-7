(* BEC7_1887.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1887) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1887_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RB_1LE1LB_---1RF_1RB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1887_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1RC_0LA1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1887_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_1LA0LC_1RF0LA_1LG0LE_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1887_03 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD1RG_1RE0LA_1LF1RE_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD1LG_1LE0RA_1RF1LE_0RA0RF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1887_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LG_1LA0LC_1RF0RB_0RG1RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1887_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LC0LE_1RD0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1887_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1LA0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1887_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1LF0LG_1LB1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1887_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RA0LE_1LB0LF_0LG1LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1887_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_0LF0LG_1RD1LC_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1887_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LE0LE_1LF0LG_1RB0LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1887_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_0RF0LG_0LB1RC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1887_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1LD0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1887_13 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1LG0LE_1LF0LB_1RC1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1887_14 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_---0LE_0LF1RG_0RG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1887_15 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0LE0RA_1LF1RG_1RC---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1887_16 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LF1LE_1RD0LB_0RC---_1LB1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1887_17 : ~halts (TM_from_str "1RB1LE_0LB0LC_1RD1RG_1LA---_0RF1RE_0RG1RC_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0RC_1LD1LG_1RA---_0LF1LE_0LG1LC_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1887_18 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_---0LF_0RG0LG_1LF0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1887_19 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA0RB_1RA1LE_0LA1LF_0RA0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1887_20 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA---_0RF0LG_1LG1LF_1RC0LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1887_21 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0RB_1LE1RC_0RF0LE_0LD1RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD0LB_1RE1LC_0LF0RE_0RD1LA_1RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1887_22 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LF1LD_1LE1LC_1RC0LG_1RA1LA_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1887_23 : ~halts (TM_from_str "1RB1LE_1LC1LF_0RC0LD_0LE1LB_1LA0LC_---1RG_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1887_24 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RA0LD_1LB0LD_1RF0RF_---0RG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LA0RD_1RB0RD_1LF0LF_---0LG_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
