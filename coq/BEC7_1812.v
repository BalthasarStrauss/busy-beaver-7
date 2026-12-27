(* BEC7_1812.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1812) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1812_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0RE0LG_1LE1LF_0LA---_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1812_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_1LG1LF_0RG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1812_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE1LG_0LF1LE_1LA---_1RE0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=10 d1=1 *)
Lemma bec7_1812_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LA_0LE1LE_1RC1LF_1LG1LE_---0LE") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B C [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1812_04 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD1RF_1LE---_0LA0LE_1LE1RF_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_0LD1LF_1RE---_0RA0RE_1RE1LF_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1812_05 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD---_0LA1LF_1LE1LD_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1812_06 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LF1RA_1RE1LD_0RB0RE_0LG0LA_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1812_07 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LF1LD_0RB0RD_1RD1LE_1LG0LA_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1812_08 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LG1LD_1LA---_1RF1LE_0RB0RF_0LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1812_09 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF0LD_0LE1LG_1LA1LD_0LB1RC_0RB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1812_10 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RG0LD_1LE---_1LF0LG_1LA1RE_0LE1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1812_11 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RC0LD_1LE0RA_1LF0LG_1RA0LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1812_12 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF0RB_1RE0LD_0RE0RB_1LG0LA_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1812_13 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF0RB_1RE0LD_0RE0RB_1LG0LA_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1812_14 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF1RA_1RE0LD_0RE0RB_0LG0LA_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1812_15 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_1RB0LG_1RF0LE_0RF0RB_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1812_16 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LC1LA_---0RE_1LF1RE_1RE1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_0RC1RA_---0LE_1RF1LE_1LE1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1812_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RE_0LG1LF_1LA---_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1812_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RD_0LG1RF_0LA---_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1812_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0LE_1RA1LF_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1812_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1LE_1RA1LA_0LG0LE_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1812_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0RE1RB_1LG1LF_0LG---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1812_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_1RE1LA_0LG1LF_---0LE_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1812_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1RD_0LD1LE_0LF0RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1812_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_0LE1LD_1RA0LF_---1RG_0LG1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
