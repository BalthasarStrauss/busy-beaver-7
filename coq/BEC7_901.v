(* BEC7_901.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 901) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_901_00 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD---_1LF0LA_0LD0LE_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_901_01 : ~halts (TM_from_str "1RB1LF_0LC0RG_---1LD_1LE1LG_1RA0LC_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_901_02 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD---_1RE1RD_1LF0RA_0RE1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD---_1LE1LD_1RF0LA_0LE1RB_0RB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_901_03 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LG_1LE0LD_0LF1LC_1LA1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_901_04 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1LC_0LB0RD_0LF0LA_1LC1LG_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_901_05 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0RC_1RE1RG_1LA1RC_1LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD0LC_1LE1LG_1RA1LC_1RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D F A [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_901_06 : ~halts (TM_from_str "1RB1LF_1LC---_1RD0LC_0RD1RE_1LA1LC_0LG1LG_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_901_07 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_0LB1LC_1RA1LA_1LC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_901_08 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1LA1RF_0RG0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1RA1LF_0LG0LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_901_09 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1RG1RF_1LE0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1LG1LF_1RE0LB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_901_10 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RE0LD_1LB0LC_---0RA_0RG0RE_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1LE0RD_1RB0RC_---0LA_0LG0LE_1LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_901_11 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RC_0LD0LE_1RF1RC_1RA0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LC_0RD0RE_1LF1LC_1LA0LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_901_12 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RG_0RE0LG_1LF0RE_0LF0LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LG_0LE0RG_1RF0LE_0RF0RA_1LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_901_13 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LE_0LA1LC_1RB1LE_0LG---_0RG1LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_901_14 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LG_1LF1LE_0LD0LC_1LA1RB_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_901_15 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RE_1LA1LE_1LG0LA_1LA0RC_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_901_16 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD0RA_1LE0RD_0LB1LC_1LE0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_901_17 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD1LC_0LB0RD_1LB0LF_0LG0LA_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_901_18 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RC_0LE1RD_---1LA_0LA1LF_0LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_901_19 : ~halts (TM_from_str "1RB1LG_0LC---_1RE1LD_1LB0LG_1RF1LE_0LC0RF_1RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_901_20 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0RB0LE_0LF1RG_0RG---_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_901_21 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RD0LB_1RE---_0LF0RE_0RD1LA_0LC0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_901_22 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LA0RD_0RC1RF_1LF1LE_1RC0LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_901_23 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LE0LD_0LC---_1LA1LE_0RB0RF_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_901_24 : ~halts (TM_from_str "1RB1LG_0RC0LA_0LD0RB_0LE---_1RA1LF_0LD0LG_0LA1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.
