(* BEC7_680.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 680) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_680_00 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD1RC_0RB0LD_0LD0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD1LC_0LB0RD_0RD0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_680_01 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RC_1LB1RG_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD0LC_1RB1LG_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_680_02 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD1LG_1LE0LA_1RF1LD_1RA0RB_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_680_03 : ~halts (TM_from_str "1RB0LC_0LA0RG_1LD1LE_1RC---_1LF0LE_1RG1LE_0RA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_680_04 : ~halts (TM_from_str "1RB0LC_0LB1LA_1LD1LG_1RE0LG_1RF1LE_0LD0RF_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_680_05 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1RC_1RE0LD_0RE0LF_0RB1LG_0LA0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_680_06 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD1RF_1LE1RB_1RB0LE_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LD_1RD1LF_1RE1LB_1LB0RE_0LG1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_680_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LC_1LG0LE_1RF1LE_0LC0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_680_08 : ~halts (TM_from_str "1RB0LC_1LC---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_680_09 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RD1LC_1RE0RD_0LB1LC_0LG0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_680_10 : ~halts (TM_from_str "1RB0LC_1RC0RB_0LD1LE_1LF1LE_0LF1LA_1RB1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_680_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0LC1LG_0RF---_1RA0RE_0LF0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_680_12 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RC0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LC0RE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_680_13 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LE_1LB1LF_---1LC_1RG0LF_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_680_14 : ~halts (TM_from_str "1RB0LC_1RC1LB_0RD0RC_1LE1RC_0LF---_1LA1LG_1RF0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_680_15 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD1RG_1LA1LD_1LF0RE_1RC---_0LD0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_680_16 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0LC1LG_1RF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_680_17 : ~halts (TM_from_str "1RB0LD_0LC1RF_---0RD_0LE1LG_1LA1LE_1LA0RF_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_680_18 : ~halts (TM_from_str "1RB0LD_1LC0LA_1RE1LA_1RE0LG_1RF1LE_0LC0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_680_19 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0LD_1LA1LD_0RB0RF_0LG---_1RA0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_680_20 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0LC_1RE1LA_0RA1LE_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0RC_1LE1RA_0LA1RE_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=00 d1=01 *)
Lemma bec7_680_21 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LA0RD_0RC1LE_1LF---_1LC1RB_1LB0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G D C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_680_22 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD---_1LA1LE_1LA1LF_0RF1LC_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_680_23 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RC_---1LE_1LF1LG_0LG1LE_0RB0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_680_24 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RC_0LF1LE_1RF0LG_1LA1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
