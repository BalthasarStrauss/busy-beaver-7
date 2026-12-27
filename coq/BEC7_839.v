(* BEC7_839.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 839) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_839_00 : ~halts (TM_from_str "1RB1LE_1LB1LC_1RD0LA_0RD0RB_---1LF_0LG1RA_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_839_01 : ~halts (TM_from_str "1RB1LE_1LB1LC_1RD0LA_0RD0RB_---1RF_0LG1LF_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_839_02 : ~halts (TM_from_str "1RB1LE_1LC0LB_1LD0LB_1RA---_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_839_03 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RF0LD_0LE0LF_1LA0RC_1RG1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_839_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0RC_0LF1LB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_839_05 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RE0LD_0RB1LE_1RA0LF_1LA0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_839_06 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RC_1RE1RA_1LF0RE_0LF0LG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD1LC_1LE1LA_1RF0LE_0RF0RG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_839_07 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_1RC1LC_1LA0LG_1LF0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_839_08 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LB_1LA0RE_0RD1RC_1RE1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_839_09 : ~halts (TM_from_str "1RB1LF_1LC1LG_0LD0LB_1LE0RA_1RF1LE_1RD0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_839_10 : ~halts (TM_from_str "1RB1LF_1LC1RG_0RD1RC_1LE1RD_0LA0LE_---1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_0LD1LC_1RE1LD_0RA0RE_---1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_839_11 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RC_0LD0LE_1RF1RC_1RA0RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LC_0RD0RE_1LF1LC_1LA0LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_839_12 : ~halts (TM_from_str "1RB1LF_1RC0RA_0LD0RC_0LA0RE_1RD0LA_1LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_839_13 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0LG_1LF1LE_0LD0LC_1LA1RB_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_839_14 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RB_1LE1RD_0LF0LE_1RB0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD1LB_1RE1LD_0RF0RE_1LB0RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_839_15 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD1LD_0LE0LG_1RF---_1RB1LF_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_839_16 : ~halts (TM_from_str "1RB1LG_0LC0RB_1LF1LD_1LE0RA_0LC0LG_1RD---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=00 d1=11 *)
Lemma bec7_839_17 : ~halts (TM_from_str "1RB1LG_0LC1RE_0LG0LD_1LA1LD_0RF0RE_1RB1LB_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_839_18 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RF_1LE0LD_1LB1LD_1LG0RF_0LA1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_839_19 : ~halts (TM_from_str "1RB1LG_0RC0RA_0LD0RB_0LE0LF_1LA1LC_---0LE_0LA1RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_839_20 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RB_0LE---_1RB0LF_0LG0LD_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_839_21 : ~halts (TM_from_str "1RB1LG_0RC0RG_0LD---_0LD0LE_1RA1RF_1LD0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_0RD---_0RD0RE_1LA1LF_1RD0LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_839_22 : ~halts (TM_from_str "1RB1LG_0RC1LC_0LD1RF_1RE---_0LC0LE_0LA0RF_1LA1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat G F C [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_839_23 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD0RB_1LE1LA_1LF1LE_1RC0LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_839_24 : ~halts (TM_from_str "1RB1LG_1LB1RC_0LG1LD_---1LE_1RF1LE_1RC0RF_0LA1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
