(* BEC7_435.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 435) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_435_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE---_0RB1LE_0RF1RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_435_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_0LC1LF_1RF---_0RB1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_435_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LE0LG_1LF0LC_1RA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_435_03 : ~halts (TM_from_str "1RB0RA_1LC0RG_---1LD_0LE0LB_1LF0LA_1RA1LF_0LD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_435_04 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF1LD_1RD1LE_1LB0LE_1RA1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_435_05 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LF1LD_0LE0LG_1LB0LE_1RA1LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_435_06 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_1RE1LC_0LF0RA_---0LG_1LD1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_435_07 : ~halts (TM_from_str "1RB0RA_1LC1RF_---0LD_1LE1LC_1RA1LD_0LG1RA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_435_08 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LB1LG_1RA1LD_0LE1LA_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_435_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA1LD_1LE0LF_1RC1RD_0LE1LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_435_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RE1LD_0LC0LF_0LF---_1RA0LE_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_435_11 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LC0LD_0RE1LD_1LA0LF_1LG---_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_435_12 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD1RA_1LE0LB_1RF---_1LG0LD_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_435_13 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD1LE_0LC0RA_1LC0LF_0LG0LD_1RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_435_14 : ~halts (TM_from_str "1RB0RB_1LC---_1RD1RA_1RC1RE_1LF0RG_0LF0LD_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC---_1LD1LA_1LC1LE_1RF0LG_0RF0RD_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_435_15 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RE0LD_1LE0LG_1LB1RF_0RD0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_1LE0RD_1RE0RG_1RB1LF_0LD0RC_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_435_16 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RA0LD_0LC1LB_1RB1RF_1RB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1LA0RD_0RC1RB_1LB1LF_1LB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_435_17 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LD1LB_0RE0LD_1LC1RF_0RB1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1RD1RB_0LE0RD_1RC1LF_0LB1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_435_18 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RE1LC_0RG1RF_1RD0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0LE1RC_0LG1LF_1LD0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_435_19 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RF1RD_1LE0RD_0LE0LC_1RA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LF1LD_1RE0LD_0RE0RC_1LA0LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_435_20 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RA_1LE0LD_1RB1LF_1RC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LA_1RE0RD_1LB1RF_1LC1RG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_435_21 : ~halts (TM_from_str "1RB0RC_1LB1LC_0LD0RG_1LE1LD_1RF0LE_0RF0RA_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_435_22 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LD0LC_0RE1LB_1RF1RD_1LG---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1RD0RC_0LE1RB_1LF1LD_1RG---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_435_23 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_1LG0LE_0RC1LF_1LE1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LA_1RG0RE_0LC1RF_1RE1RD_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B D (@nil Sym) (@nil Sym) [1;1;0] [0;1;0] [1;1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_435_24 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_---0LE_1LB1LF_1RE0LB_1LB0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A C [1] [0] [0;1] [1;1] 5000%N. Qed.
