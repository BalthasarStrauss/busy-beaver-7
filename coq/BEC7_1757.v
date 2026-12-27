(* BEC7_1757.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1757) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1757_00 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_0LB0RG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1757_01 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG1RD_1RA1LE_---1LF_0LB0RD_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1757_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1RD_0LB1LD_1RA1LE_0LG0RE_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1757_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE---_0RB1LE_1RF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1757_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RF1LD_0LE---_0RB1LE_0LG1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1757_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE---_0RB1LF_0RF1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1757_06 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_0LE1RB_1LA---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1757_07 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LG1LD_1LE---_1RE0LF_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1757_08 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF1LD_0LE1RB_1LB0LG_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1101 *)
Lemma bec7_1757_09 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LC0LD_0LE1LB_1RF0RC_0RG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_0RC0RD_0RE1RB_1LF0LC_0LG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1;1;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1757_10 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LB0RC_1RA1LG_0LD1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1757_11 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_0LE0LE_1LC0LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=10 d1=1 *)
Lemma bec7_1757_12 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RD1LB_---0LE_1RA1LE_0RD1LG_0LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat E A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1757_13 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_0LE0LG_1LC0LD_1RA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1757_14 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LF0LD_1LE0RB_1RD---_1RA0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1757_15 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LF1LD_0LE0LF_0LC---_1RA0RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1757_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE1LC_1LF1RE_0LG0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE1RC_1RF1LE_0RG0RA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1757_17 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LA0LD_1LB0LC_1RB0RF_0LG0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RA0RD_1RB0RC_1LB0LF_0RG0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1757_18 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LC_1RG0LE_0LG1LF_0LB0LE_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1757_19 : ~halts (TM_from_str "1RB0RA_1RC---_0RD0LA_1RE1RC_1LF1RE_0LG0LF_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_0LD0RA_1LE1LC_1RF1LE_0RG0RF_0LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1757_20 : ~halts (TM_from_str "1RB0RA_1RC0RB_1LD1RG_1RF1LE_0LE0LC_---0LA_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LB_1RD1LG_1LF1RE_0RE0RC_---0RA_0LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1757_21 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD0LE_1LF0LE_1LD1LC_1RA1LD_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1757_22 : ~halts (TM_from_str "1RB0RA_1RC1LD_1RD0LG_0LE0RA_0LG0LF_---1LB_1LC0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1757_23 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD0LE_0LF0LE_1RF1LD_0LG---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1757_24 : ~halts (TM_from_str "1RB0RB_0LB1RC_1LD0RC_0LE1LD_0RF0LG_1LA---_0LF1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
