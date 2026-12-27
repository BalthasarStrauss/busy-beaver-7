(* BEC7_1565.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1565) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1565_00 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB0LG_1RA1LE_---0LG_1RC1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1565_01 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RG0LD_0RE---_1LF---_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1565_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_0LE1LF_1RA0RB_1RE---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1565_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_0RB---_1RF1LE_1LB1RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1565_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RF1LD_0LE---_0RB1LE_1RE1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1565_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0RB_1LB0RF_1RD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0LB_1RB0LF_1LD1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1565_06 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF0LD_0LE0RE_1LA---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1565_07 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LF1LD_0LE0LG_1RA1LE_1RD---_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1101 *)
Lemma bec7_1565_08 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LC0LD_0LE1LB_1RF0LC_0RG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_0RC0RD_0RE1RB_1LF0RC_0LG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F C C (@nil Sym) (@nil Sym) [1;1;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1565_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE0LC_1RF1LG_1RA0RF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_---0RD_1RE0RC_1LF1RG_1LA0LF_1LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1565_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_1LE0LF_0LC---_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1565_11 : ~halts (TM_from_str "1RB0RA_1LC1RD_1RG0LD_1RE0LA_1LF---_1LB0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1565_12 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LA0LD_1LB0LD_1RB0RF_0LG0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RA0RD_1RB0RD_1LB0LF_0RG0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1565_13 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD1LD_0LE1LG_1RA1LE_---0RB_1LD0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A B [0] [1] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1565_14 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RD1LC_1LG1LE_1RB0LG_---1RE_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1565_15 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE1LD_1RC0LB_1RF1LG_0LD0RA_1LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1565_16 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_0LB0LG_1RA1LE_1LG1RB_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1565_17 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RD1LC_1LF1LE_---0LD_1RA1LF_1RB0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1565_18 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RC_0LE0LD_1RE0RF_1LD1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1RD1LC_0RE0RD_1LE0LF_1RD1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1565_19 : ~halts (TM_from_str "1RB0RA_1RC0LA_1RD1LE_0LC0RA_1LC0LF_1LG0LD_0RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1565_20 : ~halts (TM_from_str "1RB0RA_1RC0RA_1RD1RE_1LE1RD_0RF0LE_0LD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1LD1LE_1RE1LD_0LF0RE_0RD1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1565_21 : ~halts (TM_from_str "1RB0RA_1RC0RE_1RD0LC_0LB0LA_1LF0RG_1LC1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LE_1LD0RC_0RB0RA_1RF0LG_1RC1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1565_22 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_---0LE_0LG0LF_1RC1RB_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=10 *)
Lemma bec7_1565_23 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RD_1RG1LE_---0LF_1LD0LE_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LD_1LG1RE_---0RF_1RD0RE_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B E F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1565_24 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LF1LD_1LE---_0LB1LG_1RB1LC_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
