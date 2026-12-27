(* BEC7_545.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 545) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_545_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF0RD_1RE0LG_1LF0LE_1RA1LD_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_545_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LE_1LF1LG_1RA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_545_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0RF_1LC0LG_0LA0RF_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_545_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LC0LF_0LG1LE_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_545_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1RA0LF_0LG1LE_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_545_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_1LF0LG_1LA1LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_545_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_1RA0LF_1LG1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_545_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_1LA1LB_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_545_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LC0LE_0LF0LG_1RC---_1RC1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_545_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LE_0RB0LF_---1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_545_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RD1LC_0RG1RE_0RF0LA_0RB---_1LG0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_545_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LE1LA_0LF0LG_1RA0RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_545_12 : ~halts (TM_from_str "1RB1LA_0LC1RF_1RG0RD_1LE1RD_1LA0LE_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LF_1LG0LD_1RE1LD_1RA0RE_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_545_13 : ~halts (TM_from_str "1RB1LA_0LC1RG_1RD1RC_1RE1RD_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LG_1LD1LC_1LE1LD_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_545_14 : ~halts (TM_from_str "1RB1LA_0RC0LE_0LD1RG_1LB0LC_0RF0RE_1LC1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RE_0RD1LG_1RB0RC_0LF0LE_1RC1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D B [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_545_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RA_1LE1LG_0LF1RE_1LA0LD_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_545_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LA_0LG0LF_0RC---_1RF0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_545_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LD_0LE0LF_1RA1LD_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_545_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RB_0LE---_1RF1LD_1LG0RC_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_545_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE1RD_---1LF_1RG0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_545_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RF_1LE---_1LC1RC_1RG1RF_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_545_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD---_0LE0RG_1LF0LA_1RD1LE_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_545_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_0RE0LG_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_545_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE---_0RG1LF_1LE0LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_545_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_0LE---_1LF1RF_1LG0LD_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
