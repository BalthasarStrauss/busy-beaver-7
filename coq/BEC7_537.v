(* BEC7_537.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 537) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_537_00 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA---_0LF1LE_0LB0RF_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_537_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0RF_1LA0RE_1LF1LD_0LA0LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_537_02 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD---_1LE0RD_0LB1LE_0LA1LG_1RE0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_537_03 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RC_0LF1LE_1LD1LG_0RB---_0RB0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_537_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_0LG0RF_0LG---_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_0RG0LF_0RG---_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_537_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC0RF_0LF1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC0LF_0RF1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_537_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_1RC0LF_1RA1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_1LC0RF_1LA1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_537_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_1LF1LC_1RC1RA_---1RG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_1RF1RC_1LC1LA_---1LG_0RA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_537_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LE_1LA0RF_0RC---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RE_1RA0LF_0LC---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_537_09 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_1LG1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_537_10 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RA1LD_1LC1LB_1LA1LF_0RA---_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat E G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_537_11 : ~halts (TM_from_str "1RB0LE_0LC1LA_1LD1LB_0RB0RD_1RF0LG_1RD1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_537_12 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD1RC_1LA0RC_0LG1LD_0LC1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LD1LC_1RA0LC_0RG1RD_0RC1LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=11 *)
Lemma bec7_537_13 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LB1RD_1LA1LE_1LF1LD_1RA---_0RB0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_537_14 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RC_0LA0LG_1LF---_1RB1LF_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_537_15 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RC_0LA0LD_1LF1LA_1RG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1LC_0RA0RD_1RF1RA_1LG---_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_537_16 : ~halts (TM_from_str "1RB0LE_1LB0LC_1RD1LC_0RA0RD_1LF---_0LG1LE_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_537_17 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RE1LA_0LC1LD_1RF1LG_1LD0RF_---1RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_537_18 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RE1LD_1RA1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_537_19 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RC1LD_1LA0RB_1LF1RE_---0LG_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_537_20 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD1LG_1LE0RB_---0LF_1LC1LD_1LC1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_537_21 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RA_1LA0RC_0LA0LF_---0LG_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LA_1RA0LC_0RA0RF_---0RG_0LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_537_22 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE1LF_1LF1LA_0LA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_537_23 : ~halts (TM_from_str "1RB0LE_1RC1LG_0RD0LA_1LB0RC_1RD1LF_---1LB_0LB1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_537_24 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD0RD_1LE1RD_---1RF_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD0LD_1RE1LD_---1LF_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
