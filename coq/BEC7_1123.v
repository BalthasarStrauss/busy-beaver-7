(* BEC7_1123.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1123) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1123_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LB0LE_0LF1LE_1LA0LG_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1123_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_0LF1LE_1LG---_1RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1123_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_1LE0LF_0RB---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1123_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_1LG0LF_0RE---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1123_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LF_0LG1LF_0LA1LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1123_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RG_0LE0LA_---1LF_1RC1LE_1LG1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1123_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LF_1LE1RC_1LB1LE_0LG1LC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1123_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1RB_0LE0LF_0RC1LD_1LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1123_08 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LC1LA_1RE1RG_1RF---_0RG1RF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_0RC1RA_1LE1LG_1LF---_0LG1LF_1RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1123_09 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LA0LD_0LE1LG_1RF1LE_0RB0RF_0RE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1123_10 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LA1LD_0LE0LG_1RF1LE_0RB0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1123_11 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LG0LD_0RA---_1RF1LE_0RB0RF_0LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1123_12 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LD1LD_1LE0LA_0RA---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1123_13 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RD1RC_0RE---_1LF1RE_0LG0LF_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0LD1LC_0LE---_1RF1LE_0RG0RF_0RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1123_14 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RE1RD_1RE1RC_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1LE1LD_1LE1LC_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1123_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_0LF---_0RG1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1123_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LG_1LF1LE_0LD0LC_1RA1LC_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1123_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1123_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1RA1LE_0LF1RC_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1123_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0RF1LE_0LG1LC_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1123_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LE1LC_1RA0RF_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1123_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LG1LC_0LF1RA_0RG---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1123_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_0LG1LE_0LF1RA_0RC---_1RB1LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1123_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LA1LE_0LF0RA_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1123_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LF1LB_0RC1LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
