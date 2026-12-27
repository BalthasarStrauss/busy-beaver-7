(* BEC7_1592.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1592) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1592_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1RF0LF_1RF1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1592_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0LE_1LF1LG_1RB0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1592_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1RF0LG_1RG1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1592_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1RB0LF_0RB1LE_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1592_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1LA0LF_0LG1RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1592_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1LB0LF_0LG1LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1592_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LB0LF_0RB1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1592_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1LC0LF_---1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1592_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RG0LE_1LA0LF_---1LE_---0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1592_09 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1RF0LE_1LB0LB_0RG1RD_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1592_10 : ~halts (TM_from_str "1RB1LD_1RC1RE_1RD0LB_1LB1LA_1RF0LD_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1592_11 : ~halts (TM_from_str "1RB1LE_0LC0LB_1RD1LB_0LA1RG_1LF---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1592_12 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1RD_0LA1LG_0LF1LE_1RA0LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1592_13 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0RB_1RC0LG_0LA0LF_0LE0LD_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1592_14 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RB_1LA0LF_0LD0RC_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1592_15 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RA1LD_0LB0RG_1RF0LE_0RF0RA_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1592_16 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RA0RD_0RC0RB_1LF1RE_0LD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_1LA0LD_0LC0LB_1RF1LE_0RD0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1592_17 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1LD_0LE1LF_0LG1LC_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1592_18 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LD_1RF0RA_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1592_19 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LG_0LD0LF_1RA1LA_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1592_20 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD---_1LA0RE_0LC1RF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD---_1RA0LE_0RC1LF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1592_21 : ~halts (TM_from_str "1RB1LF_0LC---_1RD0RD_1RE1LD_0LA0RE_0LG1LD_0LC0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1592_22 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LG_1RE0LD_0LF1LC_1LA1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1592_23 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RE_1LC1LG_1LG1LF_1LA---_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1592_24 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LF1LC_1LA1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
