(* BEC7_1380.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1380) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1380_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LG_1LE0RC_0LF1LA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1380_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LA_0LG0LF_1RC1LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1380_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RG_1LE---_1LF0LD_1RG1LE_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1380_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE---_1LG1LF_0LD1LA_1RF0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1380_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LE_0LG1LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1380_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LA_0LE0LA_1LF1LD_1LG0LD_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1380_06 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LA0RB_1LD1LE_1LG0RF_---0LC_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1380_07 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RG1RD_1LE0RF_0LE1LA_0RD1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1LC_1LG1LD_1RE0LF_0RE1RA_0LD1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1380_08 : ~halts (TM_from_str "1RB1LA_1LC0LB_1RD1LB_1RE0RD_1RF1RG_1RA1LC_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1380_09 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LA1LD_1RB0LG_1RF1LE_0RB0RF_1RA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1380_10 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RC0LD_1LE1LG_0RF0LC_1RA0LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1380_11 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RD0LB_0LE1RC_1LF1LD_1RA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1380_12 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF0RD_1RA0LE_1LF1LD_0LG0LD_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1380_13 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RD1RC_0RE0RC_1LF0RE_0LF0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1LD1LC_0LE0LC_1RF0LE_0RF0RA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1380_14 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF0RA_1RE0LD_0RE0RB_1RA1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1380_15 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE1RB_1RF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1380_16 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE0LD_0RC---_1LA0LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1380_17 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LG1LD_1RE---_0RE0RB_1RE0LF_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1380_18 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LC1LA_---0RE_1LE1RF_0RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_0RC1RA_---0LE_1RE1LF_0LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1380_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_1LF0LG_1LA0RE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1380_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RA_0LF---_1RG1LE_1LG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1380_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1RE_---1LA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_1380_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LA1LC_0LF0RA_0RB0LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B C [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1380_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LF1LC_0LD0RA_0RF1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1380_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LG1LC_0LF0RA_1LD0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
