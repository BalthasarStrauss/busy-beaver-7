(* BEC7_983.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 983) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_983_00 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LC_1RE0RD_0LE1LF_0LA0RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=00 d1=01 *)
Lemma bec7_983_01 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RA1LB_0RB0LE_1LF1RA_1LE---_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G D B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_983_02 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_1LE1LB_1LF---_0RB1RA_1LA0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_983_03 : ~halts (TM_from_str "1RB0LG_0LC1RA_1LD1LC_0LE---_1RF1LE_0RA0RF_0LE1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_983_04 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RE1LD_0LB0RE_1RF1LE_1LG0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_983_05 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LD0LE_1RF1LE_1RB0RF_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_983_06 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RE0LD_1LB0LD_---0RF_1RB1RC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LE0RD_1RB0RD_---0LF_1LB1LC_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_983_07 : ~halts (TM_from_str "1RB0LG_1RC---_0LD0RF_1RA1RE_1RF0RA_1LA0RE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0RD0LF_1LA1LE_1LF0LA_1RA0LE_0RA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_983_08 : ~halts (TM_from_str "1RB0LG_1RC1LC_1RD1LC_0RE0RD_0LF1LC_1LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_983_09 : ~halts (TM_from_str "1RB0RA_0LC0LB_1LE0RD_1RC0LF_1LG1LD_1LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_983_10 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0LC0LG_1LF---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_983_11 : ~halts (TM_from_str "1RB0RA_0LC0RE_0LE1LD_1LC---_0RF0LG_1RA1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_983_12 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE1RD_0LE---_1RA1LF_1LG1RB_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_983_13 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RG_0LF1LB_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_983_14 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE1LD_0LE---_0RB0LC_1LG0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_983_15 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LF1LD_0LE0LG_0RB---_1RA1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_983_16 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LG1LD_0LE1LC_0LF---_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_983_17 : ~halts (TM_from_str "1RB0RA_0LC1RA_---1LD_0LE0LG_1LF1LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_983_18 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_0RE0LF_1RB0LG_---1LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_983_19 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1RG0LB_---1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_983_20 : ~halts (TM_from_str "1RB0RA_0LC1RG_---1LD_0LE1LF_1RF0LD_1RA1LD_1LB1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_983_21 : ~halts (TM_from_str "1RB0RA_0LC1RG_---1LD_0LE1LF_1RF0LD_1RA1LD_1LF1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_983_22 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LD_1LE0LG_1RF1LC_1RA1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_983_23 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LE_1RE---_1LF0LC_1RG0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_983_24 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RG0RE_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
