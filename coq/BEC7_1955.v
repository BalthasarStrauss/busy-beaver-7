(* BEC7_1955.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1955) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1955_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RD0LC_0RD1LA_0LA0RB_1LG1LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1955_01 : ~halts (TM_from_str "1RB1LF_1LC1RG_0RD1RC_1LE1RD_0LA0LE_1RB1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_0LD1LC_1RE1LD_0RA0RE_1LB1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1955_02 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RD1RC_1LE0RD_0LE0LF_1RB1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1LD1LC_1RE0LD_0RE0RF_1LB1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1955_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RA_1LG1LE_0LF0LF_1LA0LD_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1955_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_1LE0RA_0LF1LE_1LA0LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1955_05 : ~halts (TM_from_str "1RB1LF_1RC1LG_0LD0RC_0LA0RE_1RD1LE_1LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1955_06 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LD1RC_0LG1RE_1RF1LE_0RB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1955_07 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LB1LE_1RD0LF_---1LG_1LA1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1955_08 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_0LE0LG_0LC---_1RB1LF_1RF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1955_09 : ~halts (TM_from_str "1RB1LG_0LC1LA_1LC1LD_1RE0LD_0RE1RF_1LB0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1955_10 : ~halts (TM_from_str "1RB1LG_0LC1LA_1RD1LC_1LB0LE_1RF1LE_0RD0RF_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1955_11 : ~halts (TM_from_str "1RB1LG_0RC0LG_1RD---_1RE1LB_1RF1LE_0LD0RF_1RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1955_12 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RA_1LE---_1RA0LF_0RG1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1955_13 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RD_1LC1LE_1RC0LF_0LA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1955_14 : ~halts (TM_from_str "1RB1LG_1LC---_0LG1RD_1RE1LD_0RF0RE_0LB0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1955_15 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_1RE0RD_0LE1LF_0LG1LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1955_16 : ~halts (TM_from_str "1RB1LG_1LC0LD_0LG1LD_1RE1LD_0RF0RE_0LB1RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1955_17 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RE0LD_0LC1LB_1LB1RF_0RC1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LE0RD_0RC1RB_1RB1LF_0LC1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1955_18 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LC0LD_0LE0RF_1RD1RE_1LA1RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RC0RD_0RE0LF_1LD1LE_1RA1LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1955_19 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RE0LD_1LE0LA_0LF0LG_1RA---_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1955_20 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RD1LC_1RE0RD_0LF1LB_0LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1955_21 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LG1LD_1RE1LD_0RF0RE_0LB1LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1955_22 : ~halts (TM_from_str "1RB1LG_1LC1LC_0LG1RD_1RE1LD_1RF0RE_0LB1LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1955_23 : ~halts (TM_from_str "1RB1LG_1LC1LD_---1RD_1RE1LD_1RF0RE_0LG1LB_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_1955_24 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LE1LA_1LB0LD_1RF0RE_1LC1RE_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.
