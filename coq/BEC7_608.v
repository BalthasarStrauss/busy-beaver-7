(* BEC7_608.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 608) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_608_00 : ~halts (TM_from_str "1RB1LE_1RC---_0LC1LD_0LE1RE_0LA0LF_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_608_01 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1LC_1RE0LC_1LG0RF_0RE1RD_1RD1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_608_02 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_1RB1LE_0RB0LF_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_608_03 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RF0LA_1LF0LE_0LG0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_608_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA1RD_0LF0LA_1RB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_608_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD0RB_0LG1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_608_06 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA0LE_1LF1RC_---1RB_1LB0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_608_07 : ~halts (TM_from_str "1RB1LF_0LC1LB_1RD1LC_0RE0RD_1LA1RE_0LG0LB_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_608_08 : ~halts (TM_from_str "1RB1LF_0LC1LC_0RE1RD_1RE0LG_1LA0RC_---1LE_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_608_09 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD1LG_0LE0RD_0LA1RE_1LB---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_608_10 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_0RE0RD_1LE0LF_0RG1LA_0LC0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_608_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RC0LD_1LA1LG_0RB---_1RC0LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_608_12 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0LC_1RE1LC_0RA0RE_1RG0LE_1RA1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat C E A [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_608_13 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LB_1RE1LD_0LC0RE_1LG0LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_608_14 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD1LC_0LB0RD_1RC0LF_1LG0LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_608_15 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD0RG_0RA0LE_0LD1LC_1RG---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD0LG_0LA0RE_0RD1RC_1LG---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_608_16 : ~halts (TM_from_str "1RB1LG_0LC---_1LD1LC_1RE0LC_1LA0RF_0RE1RD_1LD1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_608_17 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE0LG_1RF---_1RB1LF_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_608_18 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE0RC_0LF1RG_0RG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_608_19 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD0LC_0RD1RE_1LF0RE_0LB0LA_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_608_20 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LG1LD_1RE1LD_1RF0RE_0LB1LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_608_21 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD1LC_1LE0RD_1RB0LG_0LD1RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_608_22 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LD0LC_0RE0LA_1RF0RE_1RA0RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1RD0RC_0LE0RA_1LF0LE_1LA0LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_608_23 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE0LD_1LB0LD_---0RF_1RB1RC_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LE0RD_1RB0RD_---0LF_1LB1LC_0LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_608_24 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0LF_1RC1LE_1LF1LD_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
