(* BEC7_1909.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1909) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1909_00 : ~halts (TM_from_str "1RB1LD_1LC---_1LG0RD_0LF1RE_0LA0RE_1LC0LB_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1909_01 : ~halts (TM_from_str "1RB1LD_1RC0LD_1RD---_1LE0LA_1RF1LB_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1909_02 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RG_1LA1LD_1LB1LF_1LB---_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1909_03 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RE_1LA1LC_0RC1RF_0LB---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=10 *)
Lemma bec7_1909_04 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA1RG_0LF0LE_0LD---_0RB1LA_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA1LG_0RF0RE_0RD---_0LB1RA_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D F [0] [0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1909_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LA1LC_0LF1RG_1LB---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1909_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RG_1LE0LA_1LA1LF_---0LD_1RC0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1909_07 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA---_0RE1RD_1LF1RE_0LG0LF_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA---_0LE1LD_1RF1LE_0RG0RF_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1909_08 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD1LA_1RF1LC_1LE0LC_---0RG_0RE0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1909_09 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD1RB_1LA0LD_1RC1RF_0RG0RB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD1LB_1RA0RD_1LC1LF_0LG0LB_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1909_10 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD1RB_1LA0LD_1RC1RF_1RB0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD1LB_1RA0RD_1LC1LF_1LB0LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1909_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RF_1RC0LE_1LA0LE_1RB0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LF_1LC0RE_1RA0RE_1LB0LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1909_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0LE_1LF0LG_1LB1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1909_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1LD0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1909_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LB0LF_1LA1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1909_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RE1LE_0LG0LF_1LA---_0RB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1909_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0RD0RC_1LE1RD_1RA0LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1909_17 : ~halts (TM_from_str "1RB1LD_1RC1RA_0LA0RE_1LB0LD_0RF---_0LB0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LA_0RA0LE_1RB0RD_0LF---_0RB0LG_1LF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1909_18 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0LD_1LE1LC_1LF---_1RG0RA_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1909_19 : ~halts (TM_from_str "1RB1LE_0LC0RB_0RD1LD_1RA0LF_1LF0LB_1LG---_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1909_20 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RA_1LB1RD_1RE0RF_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LA_1RB1LD_1LE0LF_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1909_21 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RA_1LB1RD_1RF0RG_1LD0RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LA_1RB1LD_1LF0LG_1RD0LE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1909_22 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD0RD_0LA---_0LF0LB_1LA1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1909_23 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA0LD_1RC0RD_0LF---_1RG0LB_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1909_24 : ~halts (TM_from_str "1RB1LE_1LC1LF_1RA0LD_0LE1LB_1LA0RC_---1RG_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
