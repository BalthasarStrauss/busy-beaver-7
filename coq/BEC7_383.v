(* BEC7_383.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 383) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_383_00 : ~halts (TM_from_str "1RB1LD_1LC---_0LD0LB_1RE0LA_1RF1LE_0RG0RF_0LB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_383_01 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RG_---1RE_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_383_02 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RG_0RE0LD_1LC---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_383_03 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD0RG_1LE0RC_---0LF_1LB0LB_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_383_04 : ~halts (TM_from_str "1RB1LD_1RC0RD_1RD1RF_1LE1LA_1RC0LD_0RG0RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1LD1LF_1RE1RA_1LC0RD_0LG0LC_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C D (@nil Sym) (@nil Sym) [0;1] [1;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_383_05 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD0LA_1LA0LE_1LB1LF_0LB---_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_383_06 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD1LE_0LA1LC_1RF0LE_0RF0RB_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_383_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1LA0LF_0LG0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_383_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RG0LE_0RF0LG_0LB1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_383_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_0RF0LG_0LB1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_383_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_0RC0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_383_11 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1RB0LE_0LF1RG_1RD---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_383_12 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_0RA1LF_1LA1RG_0LG---_0RB0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat E B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_383_13 : ~halts (TM_from_str "1RB1LE_0LC0RD_0RF1LA_0LE---_1RF0LD_1RG1LF_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_383_14 : ~halts (TM_from_str "1RB1LE_0LC1LF_0RC1RD_1LA1LG_0LF---_0RD1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_383_15 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LE_1LC0LF_1LA---_0RG1LF_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_383_16 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA---_1RF0RA_0RF0LG_1LA1RD_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA---_1LF0LA_0LF0RG_1RA1LD_0RE0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_383_17 : ~halts (TM_from_str "1RB1LE_0RC1RC_0RD0RB_1RE---_1LE0RF_1LA0LG_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C E [0;0] [1;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_383_18 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LD0LC_1RD1LE_1LA1RF_---0RG_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_0RD0RC_1LD1RE_1RA1LF_---0LG_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_383_19 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_0RD1LA_1LD---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_383_20 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_1LD0LE_1LA1LF_0LD0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_383_21 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0RC_1RE1RC_0LF1LE_1LA1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_383_22 : ~halts (TM_from_str "1RB1LF_0LC---_1RE1LD_0LC0LB_0LA1RG_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_383_23 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RB_0LE0RF_1RG1RF_0LA1LB_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_383_24 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RE_1LC1LE_1LG1LF_1LA---_1LE0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
