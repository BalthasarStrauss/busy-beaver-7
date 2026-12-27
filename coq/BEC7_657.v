(* BEC7_657.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 657) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_657_00 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LD0LC_1RA0LC_1RD0RF_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RD0RC_1LA0RC_1LD0LF_1LE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_657_01 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_---1LE_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_657_02 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_1RB1LA_1LD---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_657_03 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB1RG_0LF1LF_0LA1LE_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_657_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RE1LA_1RF0LG_1RC0LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_657_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LE_0LD0RF_0RG1RB_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_657_06 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LC1RD_1LA0RF_---1LD_0RG1RC_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_0RC1LD_1RA0LF_---1RD_0LG1LC_1RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_657_07 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD0RC_0LA1LD_1LF1LD_0LG---_0LB0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_657_08 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_0RD0LE_1RA1RC_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_657_09 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE0LF_1RC0LG_1LA0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_657_10 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RD1LC_1RE0RD_0LF1RG_0LA1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_657_11 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LA1LD_1LE1LC_1RA---_0RA0LB_0LF0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C G B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_657_12 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LB_1RE---_0LC0RE_1LG0LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_657_13 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RE_1LA1LC_1RB0LA_1LG0RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_657_14 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LC0RD_0RG0LE_1LE0LF_1LA1RC_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_657_15 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_---0LE_1LG0LF_1LA0LA_1LC1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_657_16 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0RG_1LD0LE_1LF1LA_1RG1LE_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=001 *)
Lemma bec7_657_17 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RE_1LA0LD_1RB0RF_0LG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LE_1RA0RD_1LB0LF_0RG0RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_657_18 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD1LG_1RE0RD_0LB0LF_---1RC_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_657_19 : ~halts (TM_from_str "1RB1LG_0LC---_0LD1LC_1RE1LA_1RF0LF_1LC0RF_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_657_20 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RE0LD_1RE1LF_1RA0LA_---0LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_657_21 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LF1LD_0LE---_0RC1LE_1LG0RB_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_657_22 : ~halts (TM_from_str "1RB1LG_0LC1LB_1LD1LA_1RE0LC_0LA0RF_0RE1RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat C F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_657_23 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD0LC_1RE0LC_1LA0RF_0RE1RD_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_657_24 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD0RB_1RE0LF_0LF1LE_1LA---_0LA0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.
