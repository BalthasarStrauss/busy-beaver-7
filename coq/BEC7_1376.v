(* BEC7_1376.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1376) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1376_00 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1LC1RG_---1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1376_01 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1RG1LC_---1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1376_02 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LE1LD_1LE0LC_1LF1LC_0RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1376_03 : ~halts (TM_from_str "1RB0RA_0RC0LB_0LD0RA_1LE---_1LF1LC_1LG1RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1376_04 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD1RC_0LE1LB_1RA1LE_0LG1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1376_05 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD0RF_1LE0LC_1RF1LC_1RA1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1376_06 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LD_1LE0LG_1LF1LC_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1376_07 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LB_1LE0LG_1LF1LC_1RA1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1376_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1LF0LG_1RA1LB_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1376_09 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LF0RD_1LE0LD_0LB0RG_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1376_10 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LB1LD_0LE0RB_1RC1LG_1RA1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1376_11 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_0LB1LG_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1376_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1LD_0LB1LF_1RD---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1376_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF0RD_0LE1LD_1LB---_1RA1LF_0LB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1376_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0RA_1LB1RF_1RC1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0LA_1RB1LF_1LC1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1376_15 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE1LB_0RD0LG_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1376_16 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LD1LA_1LD0LE_1LF1LG_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1376_17 : ~halts (TM_from_str "1RB0RA_1LC0RD_---1LD_1RC0LE_1RA1LF_1LE0LG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1376_18 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_0LE0LE_1LC0LG_1RA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1376_19 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LD0LB_1LE---_1LF1LE_1RG0LG_1LE1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1376_20 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE1LD_0LC0LF_0LF---_1RA0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1376_21 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE1LD_0LB0LG_1RA1LE_---1RB_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1376_22 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RF1LD_0LE0RA_1LB0LE_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1376_23 : ~halts (TM_from_str "1RB0RA_1RC0RA_0LD0LG_1LF0LE_1LD1LC_1RA1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1376_24 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LC1RD_1LE1LB_1LF1RE_0RD0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_0RC1LD_1RE1RB_1RF1LE_0LD0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
