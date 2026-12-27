(* BEC7_1933.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1933) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1933_00 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RA_1LF1LE_0LF0LF_1LA0RG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1933_01 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RE_1LA1LC_1RB0LA_1LG0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1933_02 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD0RG_1LA0LA_1LF0RE_0LF0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD0LG_1RA0RA_1RF0LE_0RF0RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1933_03 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1RC1LE_0RF1LG_---0LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1933_04 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_0LE0LG_1RF---_1RB1LF_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1933_05 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LD1RC_0LG1RE_1RF1LE_0RB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1933_06 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RB_1RE1RA_0LF1RB_1LG0LF_0LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1933_07 : ~halts (TM_from_str "1RB1LG_0RC0LD_1RD0RB_0LE0LF_---0LF_1LF1RA_0LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1933_08 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RC_1LE0RB_1LB0LB_1LA0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1933_09 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LB_0LG1LF_0LD---_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1933_10 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RC_1LE0LF_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1933_11 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC0LD_1LA1LE_0LF0RE_1LB---_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1933_12 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD0LC_1RE1LC_1RF0RE_0LB1RE_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1933_13 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RB_0LE1LA_1RC0LF_1LE1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1933_14 : ~halts (TM_from_str "1RB1LG_1LB0RC_1RE1RD_0RC0RD_1LF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB0LC_1LE1LD_0LC0LD_1RF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1933_15 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_1RE0RD_0LE1LF_0LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1933_16 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LF0LD_1RE1LD_0RB0RE_0LD0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1933_17 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LC1LD_1RD1RE_0RF0RB_1LA1RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RC1RD_1LD1LE_0LF0LB_1RA1LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1933_18 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RC1RD_0LF1LE_1RB1LE_0LA1LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1933_19 : ~halts (TM_from_str "1RB1LG_1LC1LC_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1933_20 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RB_1RE0RC_1LF0LC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LB_1LE0LC_1RF0RC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1933_21 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1LA_1RE0LE_1LF0RE_0LC1LF_0RG0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1933_22 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LG1LE_0RF1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1933_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD---_0RE0RB_0LF0LC_0LA1RD_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1933_24 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD---_0RE1RD_1LF1RE_0LA0LF_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1LD---_0LE1LD_1RF1LE_0RA0RF_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
