(* BEC7_206.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 206) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_206_00 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RB1LD_0LE0LG_0RB1LE_1RA1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_206_01 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD1LD_0LB1LE_1RA1LE_0LG0RE_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_206_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LG1LD_0RE---_0LF1LE_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_206_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1LE_0RB1LE_1RC---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_206_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1RD_0LE1LE_0RB1LD_0RD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_206_05 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LF1RD_0LE1LD_1RA1LE_0LG---_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_206_06 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RC1LD_0LE0LG_1LF---_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_206_07 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LG0LD_1RE1RB_1LF---_1LB0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_206_08 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_1LB1LG_1RF1LD_0LE0RA_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_206_09 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_0LE0RC_1LC0LE_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_206_10 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RF0LD_1LE1RA_1LC0LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_206_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_---1LD_1RC0LE_1LF0LD_1LG1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_206_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE1LD_0LC0LG_1LF0RC_1RA1LE_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_206_13 : ~halts (TM_from_str "1RB0RA_1LC1RB_0RE1LD_1LC0LE_1RF1LE_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_206_14 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LF1LD_0LE0LA_1LB0LG_1RA1LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_206_15 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD1LB_1LE1LD_1RF1RG_---1RA_0LD0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_206_16 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LF0LD_0RE1LG_0LC0RA_1RA1LC_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_206_17 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD1LC_0LE0LF_0LF1LE_1RG1RD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_206_18 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD1RG_0RF1LE_1LD0LE_1RA1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD1LG_0LF1RE_1RD0RE_1LA1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_206_19 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0RG_0LB0LE_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_206_20 : ~halts (TM_from_str "1RB0RB_1LC0RB_0RD1LD_0LE1LD_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_206_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RG_0RF0RA_1RD0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LG_0LF0LA_1LD0LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=11 *)
Lemma bec7_206_22 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD1LD_1RE0LC_1RF0RA_1RB1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD1RD_1LE0RC_1LF0LA_1LB1LG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D C [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_206_23 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RE1LC_0RG1RF_1RD0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0LE1RC_0LG1LF_1LD0LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_206_24 : ~halts (TM_from_str "1RB0RC_1LC0LB_1LF0RD_---0RE_1LB1RG_0LA0LB_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RB_1RF0LD_---0LE_1RB1LG_0RA0RB_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
