(* BEC7_570.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 570) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_570_00 : ~halts (TM_from_str "1RB1LF_1LC1RB_0RD0LC_0LB1RE_0RA0RG_0RE1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_0LD0RC_0RB1LE_0LA0LG_0LE1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_570_01 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LA1LD_1LE0RA_0LF---_1LC0LF_1RB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat C G B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_570_02 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RC_0RE1RG_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LC_0LE1LG_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_570_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RE_0LE1LC_1LA0RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_570_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RE_1LE0LF_0LG0LF_1LA1LD_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_570_05 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_1LE1RD_---0LF_1LA0LD_1LC1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=11 *)
Lemma bec7_570_06 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RG_1RE1RD_1LA0RB_1RE0LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD0LG_1LE1LD_1RA0LB_1LE0RF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_570_07 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD0RC_0LE1LG_---1LA_0LA1LF_0LD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_570_08 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0LG_0LE0RA_0LG0LA_---1LD_1LC0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_570_09 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1RB_1LE0RD_0LE0LF_0RB0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD1LB_1RE0LD_0RE0RF_0LB0RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_570_10 : ~halts (TM_from_str "1RB1LG_0LB0RC_1RD---_1LE1RC_0LE1LF_1RF1RA_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_1LD---_1RE1LC_0RE1RF_1LF1LA_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_570_11 : ~halts (TM_from_str "1RB1LG_0LC0LA_0LD1LC_1RE0LC_1RF0RF_1RB0RE_---0RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_570_12 : ~halts (TM_from_str "1RB1LG_0RC0LC_0LD1LC_1RE1LC_0RF0LA_1LD0RE_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_570_13 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LB_0LF1LC_1LG0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_570_14 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LD1LE_0RC0LF_1RC1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_570_15 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD0RB_1LE---_0LC0LF_1LA0LA_0LA0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat G C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_570_16 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD1LF_1RE1LD_0LC0RE_---0LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_570_17 : ~halts (TM_from_str "1RB1LG_1LC1LE_1RD1LB_1LC0RE_0LF0RD_1LB0LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_570_18 : ~halts (TM_from_str "1RB1LG_1RC---_0LC1LD_1RE0LD_0RE1LF_0RG0LG_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_570_19 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LF1LE_1RB1LE_0LA---_0RG1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_570_20 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1RD_0LE1RF_0LA1LD_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_570_21 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RC_1LA1LE_1LF1LB_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_570_22 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LA_0LE1LC_1RB1LF_0LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_570_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_0LF1LC_1RB1LE_0RG1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_570_24 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RD_0LF1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
