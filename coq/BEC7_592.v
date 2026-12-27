(* BEC7_592.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 592) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_592_00 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LA_1LC0LF_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_592_01 : ~halts (TM_from_str "1RB1LE_1LC1RB_---1LD_1RA0LE_0LF1LE_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_592_02 : ~halts (TM_from_str "1RB1LE_1RC---_0LC1LD_0LE1RE_0LA1LF_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_592_03 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LE1RF_1LG1RF_0LA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_592_04 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD1RB_1LA0RD_0LB1LA_0LG1LB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_592_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LD1RG_0LF1RE_1LF---_0LA1LC_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_592_06 : ~halts (TM_from_str "1RB1LE_1RC0RE_0RD1LB_1LD0RC_0LF1LA_1LG---_0LB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_592_07 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RC_0LA1LD_0LG1LF_1LD0LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_592_08 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LD_1RF---_1LA0LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_592_09 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RF0LA_1LF0LG_1RB0LA_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_592_10 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0RE0LE_0LF0RB_1LA1LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_592_11 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD0RC_0LA1LD_1LG1LF_0LB0RC_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_592_12 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD0RC_0LA1LE_1LF1LD_0LG---_1RF0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_592_13 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RC_0LA1RB_1LF1RB_0LG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_592_14 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RB_0LE---_1LG1LF_1LE0LF_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD1LB_0RE---_1RG1RF_1RE0RF_1RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_592_15 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE---_1RA0RD_1LG0LF_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_592_16 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE0LF_1RC1RA_1LA0LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_592_17 : ~halts (TM_from_str "1RB1LF_0LC0RC_0LA1RD_1RE---_0RB0RE_0LG1LF_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_592_18 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LF1LD_1RB1LB_1RA0RB_1LA1RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F E B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_592_19 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1LE1RC_0LA0LE_1RC0LG_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LG_1RE1LC_0RA0RE_1LC0RG_0LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_592_20 : ~halts (TM_from_str "1RB1LF_0RC0LE_0LD0RG_1LB0LC_0RF0RE_1LC1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_0RD0LG_1RB0RC_0LF0LE_1RC1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_592_21 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RB_0LD0LE_1LE1RA_0LA0LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_592_22 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LG_1LE1RF_---0LF_1RC1LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_592_23 : ~halts (TM_from_str "1RB1LF_0RC1RD_0RD---_1RE0RG_1LA1LE_0LF0LE_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_0LD---_1LE0LG_1RA1RE_0RF0RE_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_592_24 : ~halts (TM_from_str "1RB1LF_1LB0RC_0RB1LD_0LE1RG_1RC0LA_1RD1LA_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.
