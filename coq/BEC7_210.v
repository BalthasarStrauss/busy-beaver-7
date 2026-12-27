(* BEC7_210.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 210) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_210_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LG_1LE---_0LF1RA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RA_1LE1LG_0LF1RF_1LA0LD_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE0RB_0LF1LB_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_210_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LA_0LG0LF_1LE---_1RB0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LF_0LF0RB_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_210_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE1LA_0LG1LF_1LE---_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_0LG1RB_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_0LB0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LF_1RC1LD_---1LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_210_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_0LE---_1LF0RF_1LG0LD_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_210_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_1RE1LG_0LF1LE_0LG---_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_210_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE1LG_1RF1LF_0LD---_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0RE1LF_0LA1LE_0LE1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LC1LE_1LG0LF_0LA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_210_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RC0LE_0LF1LE_1LA1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE1LF_0LA1LE_0LG0LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE1LG_---1LF_0LA1LF_1RE0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_17 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD1RC_1RD1RE_1LF0RE_0LF1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD1LC_1LD1LE_1RF0LE_0RF1RA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_18 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RD1RC_1RE0RG_1LF1RE_0LA0LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_0LD1LC_1LE0LG_1RF1LE_0RA0RF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_210_19 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RG1RD_1LE0RF_0LE1LA_0RD1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1LC_1LG1LD_1RE0LF_0RE1RA_0LD1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_20 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LF1LA_1RE1LD_0RB0RE_1LG0LA_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_21 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LG1LD_1LA---_1RF1LE_0RB0RF_1RA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_210_22 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE0LD_0LC1LC_1RF0LC_1RG---_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE0RD_0RC1RC_1LF0RC_1LG---_1RD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_210_23 : ~halts (TM_from_str "1RB1LA_1LC0RC_1LD0LC_1LE1LC_0RF---_1LA1RG_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G F [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_210_24 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF0LD_1RE0LD_0RE0RB_1LA1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
