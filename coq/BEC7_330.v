(* BEC7_330.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 330) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_330_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_0LG0LF_0RD1RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_330_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LA1LE_0LG1LE_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_330_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LG1RF_0LA1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_330_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_1LG1LF_0RB---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_330_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LE_1LF1LE_0RF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_330_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE1LF_0LA1LE_1LG0LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_330_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LA_0LE0LA_0LF1LD_0LG1LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_330_07 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RC1RD_0LE0RB_1LG1LF_0LG---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_330_08 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF0RD_1RA0LE_1LF1LD_0LG0LD_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_330_09 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RG1RD_1RE1RD_1LF0RE_0LF0LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LG1LD_1LE1LD_1RF0LE_0RF0RA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_330_10 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RD1RC_0RE0RG_1LF0RE_0LF0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_1LD1LC_0LE0LG_1RF0LE_0RF0RA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_330_11 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RD1RC_0RE1RD_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_1LD1LC_0LE1LD_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_330_12 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE0RA_1RC---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_330_13 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE1RG_0LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=0 d1=1 *)
Lemma bec7_330_14 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE0LF_1RD---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 1000%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_330_15 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE1RD_0RD0RB_0LG0LA_1RD0LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_330_16 : ~halts (TM_from_str "1RB1LA_1LC1RC_---1RD_0RA0LE_0LG1LF_1LA1LD_1RB0RD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E A (@nil Sym) (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_330_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1RD_0LD1LE_0LF1LA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_330_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LF1LC_0LD0RA_1RA1LG_1LA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=10 d1=1 *)
Lemma bec7_330_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LG_1LA0LE_0RG1LF_0LE---_1LC0RA") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B C [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_330_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LG1RE_0LF---_1LC1LC_1RF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_330_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LB1LE_0LF1RC_0LG---_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_330_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1LB1LE_0LF1RA_0LG---_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_330_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE0LG_1LF0LD_1RA1LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_330_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LC1LD_0LF0RE_---0LF_1LA1LG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
