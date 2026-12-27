(* BEC7_2102.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2102) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_2102_00 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD1LA_0LE1LF_0RA1LC_1LD1RA_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2102_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LC1RD_1LF0RE_1LA1RE_1RC1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0RC1LD_1RF0LE_1RA1LE_1LC1RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2102_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA1LE_1RD1LF_1LC0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2102_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RG1LD_1LE1LB_0RB---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2102_04 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LA0LD_0LE1LD_1RF1LE_0RB0RF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2102_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA1RA_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA1LA_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2102_06 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1RB_0RE---_1LF0RE_0LF0LG_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_0LD1LB_0LE---_1RF0LE_0RF0RG_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2102_07 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_0RF0LE_---0LD_0LC1RG_1LA1RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2102_08 : ~halts (TM_from_str "1RB0LG_1RC1LC_1RD1LF_1LE0RD_0LB1LE_1RE0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2102_09 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD0RB_0RE---_1LF0RE_0LF0LG_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LA_0LD0LB_0LE---_1RF0LE_0RF0RG_1RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2102_10 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LG_1LF0RB_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2102_11 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LG_1LF0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2102_12 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1RA1RE_1LF0LG_1RB1LE_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_2102_13 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1RE1LE_1LF1LG_1RC0LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2102_14 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RD1LB_0LE0RG_1LF1LB_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2102_15 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1RE---_1RA1LE_0RG0RE_1LF0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2102_16 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_1RE---_0LB1LF_1RA1LF_0RE0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2102_17 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0LC0LB_1RF---_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2102_18 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1RE1RF_1RB1LF_1LE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2102_19 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RG1LD_0LE---_1LF0LE_1LC0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2102_20 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RA1LD_0LE1LC_1RC0LD_0RG0RG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_2102_21 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_0LC0LE_1RA0LG_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2102_22 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LE1LD_0LC0LB_1LF1RA_1RA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2102_23 : ~halts (TM_from_str "1RB0RA_0LC1RC_1RB1LD_0LE0LG_1LF1LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_2102_24 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_0LE0LE_1LF0LC_1RA1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.
