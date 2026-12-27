(* BEC7_1503.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1503) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1503_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1RE_0LF1LG_1RA1LC_0LE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1503_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1RA1LE_0LF1RA_0LG---_0LD1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1503_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LF1LC_1RB1LA_0LG1LD_1RA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1503_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1LF1LE_0LF1RB_1LG0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1503_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LG_1RA1LE_0LF1LA_0LC---_0LC1RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1503_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LA1LE_0LF1RA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1503_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RD_0LD1LE_0LF1RA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1503_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE0LA_1LF1LG_1RB0LG_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1503_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_0LE0LC_1LF0LG_1LA1LD_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1503_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LC1LD_0LE1RA_0LF---_0LG1RA_1LB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1503_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_0RE1LE_0LG1LF_0LA---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1503_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA0LE_1LC0RE_0LG0RD_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1503_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA0LE_1LC0LF_1RE---_0LE0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1503_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA1LE_0LC1LF_1LB---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1503_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1RA1LE_1RD0LF_1LD0LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1503_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1LA0LE_1LF1RD_1LD0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1503_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LE_1LA0LE_1LF0RA_1LD0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1503_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_---1LE_---0LF_1RG1LF_1RF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1503_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RG_1LA1LE_0LC0LF_0RE1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1503_19 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RC_0RE1LD_1LF0LD_1LG---_1LB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1503_20 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0LE_0LB---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0RE_0RB---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1503_21 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LE_1LC---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1RE_1RC---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1503_22 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0RC_0LD1LE_1RE1RA_---1RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0LC_0RD1RE_1LE1LA_---1LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1503_23 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_1RE1RD_1LF0RE_0LF0LA_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_1LE1LD_1RF0LE_0RF0RA_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1503_24 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LB1RE_---0RC_1RF0LD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RB1LE_---0LC_1LF0RD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
