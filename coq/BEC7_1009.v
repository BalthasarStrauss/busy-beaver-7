(* BEC7_1009.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1009) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1009_00 : ~halts (TM_from_str "1RB1LA_0RC1LF_1LD1LC_1LE0RB_---0LA_1RG0LF_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1009_01 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RD1RC_1RE0RG_1LF1RE_0LA0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_0LD1LC_1LE0LG_1RF1LE_0RA0RF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1009_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RE0LD_0LC0RB_0RF0RG_0RA---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LE0RD_0RC0LB_0LF0LG_0LA---_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1009_03 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RC0LD_1RE0RA_0RF---_1LA0LG_1LF1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1009_04 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD1RC_1LA0LD_0LF1RE_1RF0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD1LC_1RA0RD_0RF1LE_1LF0LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1009_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LF1LD_1RE0LG_0RE0RB_1LB0LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1009_06 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LD1RC_1LG0LA_1RF0LE_0RF0RB_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1009_07 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE---_0RF1RA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1009_08 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE0RA_1LA---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1009_09 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE0RB_1LA---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_1009_10 : ~halts (TM_from_str "1RB1LA_1LC1RC_---1RD_0RA0LE_0LG1LF_1RA1LD_1RB0RD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E A (@nil Sym) (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1009_11 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RD1RC_1LE0RD_0LE0LA_---0LG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1LD1LC_1RE0LD_0RE0RA_---0RG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1009_12 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD1RC_1RE0RC_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1LD1LC_1LE0LC_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1009_13 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD1RG_0RE0RC_1LF0RE_0LF0LA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD1LG_0LE0LC_1RF0LE_0RF0RA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1009_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RA_0LF1RB_1RD1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1009_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0LE_0RE1LA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1009_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1RE_1RA1LF_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1009_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_1RC1LE_0LF0LD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1009_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF1LG_1LA0LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1009_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LE0RC_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1009_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_0RB1LE_0LF0RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1009_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RF_1RF1LE_0LG0LC_1LA---_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1009_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RB1LF_0LG---_0RG1LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1009_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LG1LE_0LF1LA_0RC---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1009_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LB1LE_0LF0RE_0LG---_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
