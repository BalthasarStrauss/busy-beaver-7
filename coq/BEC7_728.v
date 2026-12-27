(* BEC7_728.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 728) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_728_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1RC1LE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_728_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_1LB0LF_1RB1LA_1RE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_728_02 : ~halts (TM_from_str "1RB1LA_0LC1RC_0RG1RD_1LE0RF_0LE1LA_0RD1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LC_0LG1LD_1RE0LF_0RE1RA_0LD1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_728_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1LE1LG_1RF0LF_1RA1RC_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RC_1LE---_0LF0LB_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_728_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE1LA_0LF1RD_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_728_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE1LB_0LF0RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_728_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE1RD_0LF1RA_0LG---_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE---_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE0LA_0LF1RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LE_1LE1LF_0LF0LB_1RA0LG_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LE_1LE1LG_0LG0LF_0RC---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_728_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LF_1LE---_0LF1LD_0RG0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_728_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RG_1LE1RG_0LF1LD_1RA0LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD0LE_1LC1LD_1RF1LE_1LF1RG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_---1RG_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1LG0RE_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LG_1RC1LF_0RG1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0RE1LG_0LF1LE_1RC1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE---_0RG1LF_1RG0LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_728_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LG_1LE---_0LF1LD_0RG1LF_1RG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LA1LE_0LG1LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1LF1RF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_1RC1LF_1LB---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_728_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE1LG_0LF1LE_1LA---_1LE0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
