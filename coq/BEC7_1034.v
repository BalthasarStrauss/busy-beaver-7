(* BEC7_1034.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1034) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1034_00 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RA_1RE1RD_1LA0RG_1RE0LF_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LA_1LE1LD_1RA0LG_1LE0RF_0LD1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1034_01 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RB_1RE1RC_0LF0LC_0RD1LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LB_1LE1LC_0RF0RC_0LD1RG_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1034_02 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RE0LD_1LB0LC_0LG0RF_1RB0RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1LE0RD_1RB0RC_0RG0LF_1LB0LE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1034_03 : ~halts (TM_from_str "1RB1LF_1RC0RA_0LD0LF_0LE1LD_1RA0LD_0RG0LG_---0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1034_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RB_1LE0LF_---0LF_1LA1LG_0LE0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1034_05 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD1RC_0RE0LD_1LC1RB_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD1LC_0LE0RD_1RC1LB_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1034_06 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RE_1LE0RD_0LE0LF_1RB1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0LE_1RE0LD_0RE0RF_1LB1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1034_07 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_0LE0RC_1LF1RG_1RB---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1034_08 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_1LE0LG_0RF---_1RB1LF_1RF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1034_09 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC0LD_1LA1LE_0LF0RE_0LD---_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1034_10 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RE0LD_0LE1LF_1LA1RA_1LE---_1LA0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0111 *)
Lemma bec7_1034_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_0LE---_0LF0RA_1LG0LC_1RE1LF") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;1;1] [0;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1034_12 : ~halts (TM_from_str "1RB1LG_1LC1LC_0LD1LC_1RE1LD_0RF0RE_1LA1RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1034_13 : ~halts (TM_from_str "1RB1LG_1LC1LE_1RD0LC_0LE1RF_---1LB_1RG0RF_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1034_14 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RG0RC_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LG0LC_0RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1034_15 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1RE---_1LF1RF_0RD0RA_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1LE---_1RF1LF_0LD0LA_0RA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1034_16 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LD0LC_0RE0RA_---1RF_0RA0RB_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1RD0RC_0LE0LA_---1LF_0LA0LB_0RF0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1034_17 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE0LD_1LB0LC_---0RF_1RB1RC_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LE0RD_1RB0RC_---0LF_1LB1LC_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1034_18 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LB1LD_1RE1LD_1RC0RE_0LG---_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1034_19 : ~halts (TM_from_str "1RB1LG_1RC0LG_1RD---_1RE1LD_0LF0RE_1RD1LB_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1034_20 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1034_21 : ~halts (TM_from_str "1RB1LG_1RC1LB_1LD0RC_1RE0LE_1LF1RC_1LA0RD_---0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1034_22 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD1RC_1LA0LD_0RF0LE_1RA0RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD1LC_1RA0RD_0LF0RE_1LA0LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1034_23 : ~halts (TM_from_str "1RB1RA_0LC0LG_1LE0LD_1LB0RE_1RF1LE_0RA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1034_24 : ~halts (TM_from_str "1RB1RA_0LC0RB_1RE1LD_1LC0LF_1LA0RB_---0LG_1LB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
