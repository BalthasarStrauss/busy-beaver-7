(* BEC7_949.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 949) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_949_00 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_1RE0RD_0LE1LF_0LA0RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_949_01 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LF0RD_1RE1LD_0RB0RE_0LA0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_949_02 : ~halts (TM_from_str "1RB0LG_0LC1LG_0RD0LB_1RE---_0LF0RE_1RD1RA_1LB0RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_949_03 : ~halts (TM_from_str "1RB0LG_0RC1RC_0LD1LC_1RE1LE_1RF1LA_1LC0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_949_04 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RE0LD_1LB0LD_1RA1RF_---1RG_1RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LE0RD_1RB0RD_1LA1LF_---1LG_1LC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_949_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA0LF_1RC---_0LB1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_949_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RE1LE_0LF1LF_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_949_07 : ~halts (TM_from_str "1RB0RA_0LC---_1RE0LD_0RC1LF_1RA0LE_1RG1LC_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_949_08 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RD1LB_0LE0RG_1LF1LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_949_09 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LD_1LF0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_949_10 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1RD_1LE0LC_1LG0LF_1LD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_949_11 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RG0LD_1RE---_1LF0LE_1LC0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_949_12 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LB1LD_0LE---_1RA1LE_1LG0RB_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_949_13 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RE1LD_0LC0LB_0LF1RA_1RA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_949_14 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RG1LD_0LE1LC_0LF---_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_949_15 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0LD_1LE0RF_0LF1LB_1LG0LF_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_949_16 : ~halts (TM_from_str "1RB0RA_0LC1RA_---1LD_1LE0LF_0LF0LD_1LG1RC_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_949_17 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_1LC0RG_0RF0LD_---1RA_0LB1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_949_18 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LF_1LG0LF_0LD0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_949_19 : ~halts (TM_from_str "1RB0RA_0RC---_1RD1LG_0LE0LB_1LF0LE_1RC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_949_20 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD---_1LE0LC_1RF1LC_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_949_21 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LB1RD_1RE0RF_1LF0RA_---1LB_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1RB1LD_1LE0LF_1RF0LA_---1RB_0RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_949_22 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD---_1RE1RD_1LF0RA_1RB1LB_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD---_1LE1LD_1RF0LA_1LB1RB_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_949_23 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LB_1LE0LG_1LF1LC_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_949_24 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RD0LC_1RE1RG_1LF1RC_---0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RD_0LD0RC_1LE1LG_1RF1LC_---0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
