(* BEC7_1117.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1117) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1117_00 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LC_1LE1RF_1LA1LD_0RG0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LD0RC_1RE1LF_1RA1RD_0LG0LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1117_01 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RD1LC_0RD1LA_0LF1LA_0LG---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1117_02 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LD0LC_1RA0RF_0LC1RF_0RG1LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RD0RC_1LA0LF_0RC1LF_0LG1RE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1117_03 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB0RE_1LF1LG_0RE0RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1117_04 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RC_1LF0LD_1LA0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1117_05 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RE_---0LA_0RF0RC_1LA0LA_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1117_06 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RC_0LD0LA_1LF1LA_1RG---_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LC_0RD0RA_1RF1RA_1LG---_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1117_07 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RA_1LE1LA_0RF0LA_0LD0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LA_1RE1RA_0LF0RA_0RD0LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1117_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RC_1LA0RC_0LA0RF_0LG1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LC_1RA0LC_0RA0LF_0RG1LA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1117_09 : ~halts (TM_from_str "1RB0LF_0LB1LC_1RD0RA_0RF1RE_1RD0RG_1LB0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1RC_1LD0LA_0LF1LE_1LD0LG_1RB0LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1117_10 : ~halts (TM_from_str "1RB0LF_0LC---_1LD1RC_1RG0RE_1LF1RE_0LD0LF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1RD1LC_1LG0LE_1RF1LE_0RD0RF_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1117_11 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RA0LD_0RB1LE_1LC0LG_1LA0LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1117_12 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD0LD_1RE0RF_1LB0RE_1LG0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1117_13 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RD1LA_1RE1LD_0LC0RE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1117_14 : ~halts (TM_from_str "1RB0LF_0RC0RD_0RD0RC_0LE1LG_1LD0LF_1LA---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1117_15 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RE_1RE---_1RC1RE_0LA1LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0LE_1LE---_1LC1LE_0RA1RG_1RE0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1117_16 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RG_1RE1RG_0LA---_0LA1LF_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LG_1LE1LG_0RA---_0RA1RF_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1117_17 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA0LE_1LG0RF_1LE---_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1117_18 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LF1LD_1LE1LB_0RA---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1117_19 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA1LD_0LE1LB_0RC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_1117_20 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0RC_0LE1RB_1LA1LE_---1LG_0LE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E C D [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1117_21 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LE0RC_0LA1LE_1LG1LB_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1117_22 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_1RE0RD_0LE1LF_0LA0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=01 d1=01 *)
Lemma bec7_1117_23 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD1LC_1RE0LG_0RF1RA_---0RE_1LA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1117_24 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1LD_1RB0LF_0RB1RA_0LA---_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
