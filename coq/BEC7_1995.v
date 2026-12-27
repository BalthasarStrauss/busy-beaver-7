(* BEC7_1995.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1995) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1995_00 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD1RG_1LE1RF_---1RA_1RD0LG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD1LG_1RE1LF_---1LA_1LD0RG_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1995_01 : ~halts (TM_from_str "1RB1LF_1RC0RF_0LC1LD_---0LE_1RA1RG_1LE1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LF_0RC1RD_---0RE_1LA1LG_1RE1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1995_02 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF0LD_1LE1LF_0LB0LF_0RA0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1995_03 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA1LD_1LE---_0LB0LG_1RB0RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1995_04 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LA1LD_1LE1RA_0RE0LC_0RB---_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1995_05 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LA_1LE---_1LF1RB_0LD1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1995_06 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RB_0LE1RA_1LF1LA_---1LC_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1995_07 : ~halts (TM_from_str "1RB1LG_1LC0LC_1LF1LD_1RE1LD_1RC0RE_0LG0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1995_08 : ~halts (TM_from_str "1RB1LG_1LC0LD_0LA0LD_1RE0LD_0RE0RF_1LB0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1995_09 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LB1RC_0LG1RE_1RF1LE_1RC0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1995_10 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RA_1LG1LE_1RD0LF_1LA0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1995_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RF_---1LE_0LC1RE_1LG0RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1995_12 : ~halts (TM_from_str "1RB1LG_1RC1RE_0RD1RC_1LA1RD_1LF0RE_0LF1LB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LE_0LD1LC_1RA1LD_1RF0LE_0RF1RB_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_1995_13 : ~halts (TM_from_str "1RB1RA_0RC1RE_0RD0LF_1LA0RA_1RF1RG_0LC1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LE_0LD0RF_1RA0LA_1LF1LG_0RC1RF_---0LD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C F (@nil Sym) (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1995_14 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD0RC_1RE1RF_1LG1RD_---0RA_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD0LC_1LE1LF_1RG1LD_---0LA_0LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1995_15 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA1LD_1LE1LF_1LC1LG_---0RB_0LE0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1995_16 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_0LE1RF_1RD1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_0RE1LF_1LD1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1995_17 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0LE0LF_1RE0RA_---0RG_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0RE0RF_1LE0LA_---0LG_1RG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_1995_18 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0RD_0RA1LE_1LF1RG_0LD0LF_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---0LD_0LA1RE_1RF1LG_0RD0RF_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F D [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1995_19 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RA1RF_1LA0RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1RA0LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1995_20 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RF0RE_0RG0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LF0LE_0LG0RD_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1995_21 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RE1LD_1RB0LD_0RB1RF_1LA0RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LE1RD_1LB0RD_0LB1LF_1RA0LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1995_22 : ~halts (TM_from_str "1RB1RA_1LC1LE_---1LD_1LA0LD_0RF0RF_0RB1RG_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_---1RD_1RA0RD_0LF0LF_0LB1LG_1LE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1995_23 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RF1LD_1LE0LD_0LB0RA_---1RG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LF1RD_1RE0RD_0RB0LA_---1LG_1LF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1995_24 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RD1RC_1LE0RC_0RG0LF_0LE1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LA_1LD1LC_1RE0LC_0LG0RF_0RE1RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
