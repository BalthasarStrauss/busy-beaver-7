(* BEC7_787.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 787) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RD_1LE1RD_---1LF_1LG0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_1LG1LA_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LE_0RG1LF_1RC1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_787_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_---1LG_1RG0RE") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_0LG0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_0LG0RE_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LE0LG_0RF1LF_1LB---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RC0LE_0LG1LF_0LA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RC0LE_0LG1LF_0LA1LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_787_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD---_0LE0LG_0LF1LD_0RG0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_787_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LD_0LE0RB_1LG1LF_1LD---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_787_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1LE_1LE1LE_0LF0LD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1LF_1RE1RC_0LC0LG_---0LC_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1RE_1RE---_1LE1LF_0LG0LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_14 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LD0LA_1LC0LE_1LF---_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_15 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LC1LA_1LE0RE_1LF1RE_---1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_0RC1RA_1RE0LE_1RF1LE_---1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_16 : ~halts (TM_from_str "1RB1LA_1LC0LC_1RE1RD_1RG1RC_1LF0RE_0LF0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RC_1LE1LD_1LG1LC_1RF0LE_0RF0RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_17 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LG1LD_1RA---_1RF1LE_0RB0RF_1RA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_787_18 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC1LD_0RD1RE_0RF1LA_0RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC1RD_0LD1LE_0LF1RA_0LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_787_19 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LE1RD_0RC0LB_0LF1LF_1RG1LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_787_20 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RG0LD_1LE---_1LF0LG_1RA0LD_0LE1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_787_21 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RE0LD_0LC1RG_0RE0RF_1LF1LD_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_22 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LD1RC_0LG0LA_1RF0LE_0RF0RB_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_23 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LF1LD_0RD0RB_1RD0LE_1LG0LA_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_787_24 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LG0LD_1LA---_1RF0LE_0RF0RB_0RB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
