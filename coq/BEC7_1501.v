(* BEC7_1501.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1501) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1501_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1LA---_1RA0LG_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1501_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_1LF1LG_1RA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1501_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LE_1RA0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1501_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_1RA1RF_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1501_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LG_1LA0LF_---1LG_1LE0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1501_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RD1LD_1RB0LE_1LG0LF_1RG1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1501_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RG1LD_0LE0LF_0LF---_1RA0LG_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1501_07 : ~halts (TM_from_str "1RB1LA_0LC1RC_0RG1RD_1LE0RF_0LE1LA_0RD1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LC_0LG1LD_1RE0LF_0RE1RA_0LD1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1501_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1LE1LF_0LF0RA_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1501_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LE_1LC1LA_1RA0LF_1RC0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1501_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RC_1LE1LD_0LF0RD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1501_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1RC1LE_0LF1LA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1501_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LB_0LG0LF_1LC---_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1501_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LC_0LF0RC_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1501_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE0RE_0LF1RA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1501_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD1RC_1LD0LE_1LF1RD_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1501_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LD0LE_1RF1LE_1LE1RG_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1501_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LF_0RF1LD_---1LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1501_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LG_---0LF_1RC1LD_1LA1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1501_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE1LF_1LG1RF_0LD---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1501_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_0LG1LF_0LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1501_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LG1RD_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1501_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1LG1LB_0LA1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1501_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RC1LE_1LG0LF_0LA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1501_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LE_0LA1LF_0LG1LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
