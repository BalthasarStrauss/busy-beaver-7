(* BEC7_1556.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1556) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1556_00 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD0RE_1RE1LD_1LF0LA_0RG0LB_---1RC") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [1;0] [1;1] [1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1556_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RB_0LA---_1RF0LE_0RG0RB_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1LB_0RA---_1LF0RE_0LG0LB_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1556_02 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD---_1LA0LA_1LA0RD_0RG0RF_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1556_03 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LE_0LD0RF_1RG1RB_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1556_04 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1RF_0LE0LE_1LB1LA_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1556_05 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD0RC_0LA1LD_1LF1RD_0LG---_0LE1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1556_06 : ~halts (TM_from_str "1RB1LF_0LB1LC_1RD1RG_1LA1RE_0RF---_0LC1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1RC_1LD1LG_1RA1LE_0LF---_0RC1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1556_07 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1RC0LE_1RA1RF_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1556_08 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LG_1LE---_1LG0RF_1LA0LF_1RA1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1556_09 : ~halts (TM_from_str "1RB1LF_1LB1LC_1RD1LC_1RE0RD_0LF0LG_0LA1LE_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1556_10 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RD1LC_0RE0RD_1LA1LB_0LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1556_11 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_---1RF_0RB0RG_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_---1LF_0LB0LG_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1556_12 : ~halts (TM_from_str "1RB1LF_1LC1RG_0RD1RC_1LE1RD_0LF0LE_1RB1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_0LD1LC_1RE1LD_0RF0RE_1LB1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1556_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RC_0RE1RG_1LF0RE_0LF0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0LC_0LE1LG_1RF0LE_0RF0RA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1556_14 : ~halts (TM_from_str "1RB1LF_1RC1LC_0RD0LE_1LD0RC_1LA---_1RG0LF_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1556_15 : ~halts (TM_from_str "1RB1LG_0LC0LG_---1LD_0LE0RD_1RF1LB_1RD1LF_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1556_16 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LE0LG_0LF---_0LC0RE_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1556_17 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LE---_0RF1LC_1RC1RA_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1556_18 : ~halts (TM_from_str "1RB1LG_0RC1RD_0LC1LA_1LE0RE_0RF1RE_1LC0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_0RC1RA_1RE0LE_0LF1LE_1RC0LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1556_19 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RB_1RE1LA_1RC0LF_1LE1LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1556_20 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LG1RB_1RE1LD_0RF0RE_0LB1LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1556_21 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LA1RD_---0RE_1RF0RE_1RC1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1RA1LD_---0LE_1LF0LE_1LC1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F G A [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1556_22 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB0LE_0LA1LD_1RF1LE_0RB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1556_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LA_0LE1LC_0LF1LD_1RA---_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1556_24 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD1RB_0LE0LC_1LF0LE_1LA1LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.
