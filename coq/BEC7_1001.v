(* BEC7_1001.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1001) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1001_00 : ~halts (TM_from_str "1RB0LF_1LC0LA_0LB1RD_0LE1LD_1RF---_1RG1LA_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1001_01 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LC_1LB1RE_---1RF_0RG0RG_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LD0RC_1RB1LE_---1LF_0LG0LG_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1001_02 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RA_1LA0LD_1RC0RG_1RA1LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LA_1RA0RD_1LC0LG_1LA1RD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1001_03 : ~halts (TM_from_str "1RB0LF_1RC0RF_0RD1RB_1LE1RA_1RA---_0RE1LG_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0LD1LB_1RE1LA_1LA---_0LE1RG_1LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1001_04 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD0RD_1RE1RC_1LB0RG_0LA0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_1LD0LD_1LE1LC_1RB0LG_0RA0RB_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1001_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD1LC_0LE0RD_0RC1LA_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1001_06 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LC_1RE0RE_1LA---_1LC1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0RC_1LE0LE_1RA---_1RC1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1001_07 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LB1LF_0RB1RA_1LC---_1LA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G E A [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1001_08 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RA1LD_0RD0LE_1RA1LF_---1LE_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1001_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LA_0RF1RE_1LF0RC_1RB1RF_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RA_0LF1LE_1RF0LC_1LB1LF_1LB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1001_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RC1LD_1LE1LB_0RF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1001_11 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LD0LD_0RE0LE_1LB1RF_1LD0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1001_12 : ~halts (TM_from_str "1RB0LG_1LC1LE_---1LD_1LA0RB_1RF0LE_0RF1RB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=11 *)
Lemma bec7_1001_13 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_1RE0LC_1LA1LE_1LA0RF_1LD0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1001_14 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LA0RD_1RC0RE_0LF---_1RD1RA_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1RA0LD_1LC0LE_0RF---_1LD1LA_0RA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1001_15 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RB_1RE1RB_1LF1RE_0LA0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LB_1LE1LB_1RF1LE_0RA0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1001_16 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA0LF_0RG---_0LB1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1001_17 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RE1LE_0LA0LF_1LA0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1001_18 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD1LF_0LE0RC_1LF---_1LA0LC_1LD0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_1001_19 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0RG_1RA1LE_---0RE_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat E A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1001_20 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RE1LD_0RE0LB_0LF1LB_1RA1LF_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1001_21 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LD_1LF0RC_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1001_22 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RE_0LF1LB_0LG---_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1001_23 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RG1LD_1LE1LB_0LF1RA_0LG---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1001_24 : ~halts (TM_from_str "1RB0RA_0LC1LG_---1LD_0LE0LF_0LF---_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
