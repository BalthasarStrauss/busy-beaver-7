(* BEC7_1900.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1900) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1900_00 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RE_1LE0LF_1RA1LE_1LD1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1900_01 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LG_1LF0LD_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1900_02 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LG_1RF0LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1900_03 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD1LE_0LE---_1RF0LG_0LG1RA_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1900_04 : ~halts (TM_from_str "1RB0RA_0LC0LG_0LD1LB_1RE---_1LF---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1900_05 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0LC0LG_1RF---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1900_06 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1RE1RF_1RA1LF_1LE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0101 *)
Lemma bec7_1900_07 : ~halts (TM_from_str "1RB0RA_0LC0RB_1LF1RD_1LE---_1RF1LD_1RA1LG_0LF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1900_08 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE0LD_1RE1LE_1RA0LF_1LD0LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1900_09 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RB_0LF0RF_0LG---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1900_10 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RG1LD_1LE1LB_0LF0RE_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1900_11 : ~halts (TM_from_str "1RB0RA_0LC1LE_---1LD_0LE0LD_1LF0RG_1RA1LF_0LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1900_12 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE0LD_1LB1LG_0RB1LC_1RA0RF_0LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1900_13 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LE1LD_0LC0LF_1RA1LC_0RC---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1900_14 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC0LF_0RB0RD_1LD0LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1900_15 : ~halts (TM_from_str "1RB0RA_0LC1RA_1RF1LD_0LE0LG_1LC1LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1900_16 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1LE---_1LG1LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1900_17 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD1LC_1LE0RG_1LG0LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1900_18 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD1LG_1LE0LD_1RF1LC_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1900_19 : ~halts (TM_from_str "1RB0RA_0RC1RA_0RD1RF_1LE0RD_0LE1LF_1RB0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LA_0LD1LF_1RE0LD_0RE1RF_1LB0LG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_1900_20 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1RA_1LE0LG_0LF0LE_0RA0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1LA_1RE0RG_0RF0RE_0LA0RC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E F [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1900_21 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RG_1RF0LE_0RF0RA_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1900_22 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RD0LC_1RE1RG_1LG1RF_0RD---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RD_0LD0RC_1LE1LG_1RG1LF_0LD---_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1900_23 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RE1LD_0LB0RG_1LF1LE_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1900_24 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RA1LF_1LG1LC_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.
