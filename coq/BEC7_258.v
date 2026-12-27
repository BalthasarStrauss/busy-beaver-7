(* BEC7_258.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 258) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0010 *)
Lemma bec7_258_00 : ~halts (TM_from_str "1RB0RG_1RC0RF_0RD1RF_0LE---_1LF0LE_1RA1LA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_0LD1LF_0RE---_1RF0RE_1LA1RA_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_258_01 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LA_1LE1RC_1LA0LE_1RA---_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1LD1RA_1RE1LC_1RA0RE_1LA---_0LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_258_02 : ~halts (TM_from_str "1RB0RG_1RC1RC_0RD1RE_1RE---_1LF1RD_0LF1LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LC_0LD1LE_1LE---_1RF1LD_0RF1RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_258_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RA1RE_1LF1LG_1LD0LE_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_258_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LG_1LF0LG_1LA1RC_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_258_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RA_1LF0LE_1LG0LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_258_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RD1LE_1LF0LE_1RA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_258_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LC1LF_1RB1RE_1RA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_258_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RG1LD_0LE---_1LF1LC_1LA0LE_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_258_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1LA---_1LC0LG_0RG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_258_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1LB1RA_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_258_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LC0LF_0LG1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_258_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_1RA0RE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_258_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1LB0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_258_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LB0LE_1RA0LF_---1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_258_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LC0LE_1LF0LG_1LA0LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_258_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RC0LE_1LA0LF_1LG1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_258_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1LG1LF_1RA0LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_258_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LD_1LA0LF_1LG1LD_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_258_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RF0LD_1LE0RG_1LA0LF_0RA1LD_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_258_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0RE1LG_1LF1LE_---0LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_258_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0RC_1LG0LF_1RC1LF_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_258_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RC_---0LF_1RC1LG_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_258_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0RE1LF_0LA1LE_1RF1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_258_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_0LA1LF_0LA---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
