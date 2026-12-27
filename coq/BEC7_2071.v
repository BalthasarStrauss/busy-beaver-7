(* BEC7_2071.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2071) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2071_00 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LB_1RE1LD_0LC0RE_1LG0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2071_01 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RG_1LE1LD_1RF1RA_1LA0LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2071_02 : ~halts (TM_from_str "1RB1LF_1RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2071_03 : ~halts (TM_from_str "1RB1LF_1RC1LB_0LD0RC_1RB1LE_1RC0LF_1LG0LA_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2071_04 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RC_0LE1RE_0LG1LA_0LA1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2071_05 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD---_1RE0RD_0RF0RB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB1LC_1LD---_1LE0LD_0LF0LB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2071_06 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_1LE---_1RF1LG_0LG1RB_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2071_07 : ~halts (TM_from_str "1RB1LG_0LC0RF_1RE1LD_1LC0LA_1RB0RB_1LB0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=111 *)
Lemma bec7_2071_08 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1RC_0RE0RG_1LE1LF_1LA0LF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD1LC_0LE0LG_1RE1RF_1RA0RF_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2071_09 : ~halts (TM_from_str "1RB1LG_0RC0LD_1RD0RB_0LE1RB_---0LF_1LF1RA_0LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2071_10 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_1LE0LF_1RF0LB_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2071_11 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD0RB_1LE1RA_---0LF_1RC0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2071_12 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LD0LB_1RE1LD_0RF0RE_0LG0RD_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2071_13 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RE0LD_1LE---_0LF1LE_1RA1LA_1RE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2071_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LG1RD_1RE1LD_1RF0RE_0LB1RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2071_15 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LF1LA_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2071_16 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LC_1RE0RD_0LB1LF_0LG1RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2071_17 : ~halts (TM_from_str "1RB1LG_1RC---_0RD---_1RE0RC_1RF1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0LD---_1LE0LC_1LF1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2071_18 : ~halts (TM_from_str "1RB1LG_1RC---_0RD0RB_1RE1RG_1LF0RE_0LF0LG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0LD0LB_1LE1LG_1RF0LE_0RF0RG_1LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2071_19 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1LC_0LE0RD_1RC1LF_0LG0RE_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2071_20 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB1LE_0LA1LD_1RF0LE_0RF0RB_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2071_21 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RF_1LA1LD_1LB1LE_0RC1RB_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2071_22 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LD_0LG1RE_0LC1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_2071_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RB_1LA1LE_1RD0LF_1LD0LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2071_24 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0RC_0LB1RA_1LF1RC_---0LG_1LA0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.
