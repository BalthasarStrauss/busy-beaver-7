(* BEC7_376.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 376) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_376_00 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1RG1RC_---1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_376_01 : ~halts (TM_from_str "1RB0RA_0LC1RG_---1LD_0LE1LF_1RF0LD_1RA1LD_1RC1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_376_02 : ~halts (TM_from_str "1RB0RA_0LC1RG_---1LD_0LE1LF_1RF0LD_1RA1LD_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_376_03 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD1RF_1LB0RG_0LB0LA_---1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD1LF_1RB0LG_0RB0RA_---1LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_376_04 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1RB_0LE0LB_1LF1LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_376_05 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD---_1RE1RD_1LF0RA_0LG1LB_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD---_1LE1LD_1RF0LA_0RG1RB_1LF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_376_06 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD1LG_1LE0LC_1LF0LC_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_376_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RF1LF_1LG0RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_376_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RG0RC_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_376_09 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0LF_1RA1LE_0RG---_0RF1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_376_10 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB1LF_1RA1LE_0RF0RG_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_376_11 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB1RF_1RA1LE_0LG---_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_376_12 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LF0RD_1LE0LD_0LB0RG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_376_13 : ~halts (TM_from_str "1RB0RA_1LC0LF_0RE0LD_0LC1RF_1LB0RD_1RE1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_0LE0RD_0RC1LF_1RB0LD_1LE1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_376_14 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB0RD_1RA1LE_0LG0RC_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_376_15 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG0LD_1LE0RB_0RB1LE_1RA1LF_1RE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_376_16 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB0RE_1RA1LE_0LG1LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_376_17 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1LB---_1LF1LC_0RF1RA_0LD0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_376_18 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1LG_1LB1RF_1RG1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1RG_1RB1LF_1LG1LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_376_19 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_1LC0LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_376_20 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_0LE0RC_1LC0LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_376_21 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LD1LC_1LE0LD_1LF1LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_376_22 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RD1LD_0LE1RF_1LB0LE_1RA1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_376_23 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RG1LD_0LE---_0LF0LE_0RB0LA_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_376_24 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD1LC_1LE1LF_1RA1LE_0LG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
