(* BEC7_1197.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1197) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1197_00 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LA_1LE---_1RF1LC_1RA1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1197_01 : ~halts (TM_from_str "1RB0RA_1LB0RC_---1RD_0LE0LF_1LG1LF_0LD0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1197_02 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RG_1RF---_1RF1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1197_03 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LD0LC_1LE0RA_0RF1LG_1RA1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_1RD0RC_1RE0LA_0LF1RG_1LA1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1197_04 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LE---_0RB1LE_1RA1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1197_05 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RC1LD_0LE0LF_0RB1LG_1RA1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1197_06 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_0RE---_1LF1LG_0LB0RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1197_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE1RD_0RB1LE_0RA---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1197_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB---_1LF1LE_1RA1LF_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1197_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD1LD_0LE1LF_0RB1LE_---1RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1197_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_0LB---_0LF1RE_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1197_11 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1RD_0LB1LE_---1LD_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1197_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LE0LD_0LE---_1LF0LG_1RG1LG_1LC0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1197_13 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_1RC1LE_1RF---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1197_14 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD1RC_0RE0LD_0LB1RF_0LA0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1RD1LC_0LE0RD_0RB1LF_0RA0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1197_15 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_0LE0LB_1LC0LG_1RA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1197_16 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_0LE0LG_1LC0LD_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1197_17 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RF1LD_0LE0RG_1LB0LD_1RA1LF_---1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1197_18 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_0LE1LC_1LF0RG_1RA---_0RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_0RE1RC_1RF0LG_1LA---_0LG0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1197_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_1LE0RF_1RF---_1RB1LG_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1197_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_1RC0LE_1LC0LE_1RA1LG_1LB---") c0.
Proof. solve_bec7_vm 1000%N 0%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1197_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG1LD_0LE0LB_0LF0LD_0RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1197_22 : ~halts (TM_from_str "1RB0RA_1LC1RD_0LD0LC_1LE0RB_1RA1LF_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1197_23 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LG0LD_1RE---_1LF0LA_1LB0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1197_24 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD1LC_1LE0LG_1RA1LE_1RB0LD_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
