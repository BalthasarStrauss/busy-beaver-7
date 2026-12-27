(* BEC7_1101.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1101) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1101_00 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RE1LD_1LA0RE_1RD0RF_---0LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1LE1RD_1RA0LE_1LD0LF_---0RC_0RA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1101_01 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD1LC_1RE0RD_1LB1LA_1LE0LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=10 d1=11 *)
Lemma bec7_1101_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0LA_0LE1LD_1RF0LD_1RB0RB_---0RB") c0.
Proof. solve_bec7_vm 1000%N 0%nat D B B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1101_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB0LE_1RF0LB_1LA---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1101_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RE1LD_0LF1LE_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1101_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RE1LE_0LF1LB_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1101_06 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1LC_1RE1LE_1RA1LF_1RB0LG_---0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1101_07 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LE1LD_0LB0RG_1RF---_1LG1RF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1101_08 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LF1LD_0RE0LG_0RG0RF_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1101_09 : ~halts (TM_from_str "1RB0RA_0LC0LG_0LD1LB_1RE---_1LE1LF_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1101_10 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0LE0LB_0RB1LB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1101_11 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LD_1LF0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1101_12 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE---_0RB0LC_1RG0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1101_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RF1LD_0LE1LF_0LB0LG_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1101_14 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RF1LD_0LE1LG_0LB0LE_1RA1LF_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1101_15 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RF1LD_0LE1RF_0LB0LG_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1101_16 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RG1LD_1LE1LB_0LF---_1RE0LG_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1101_17 : ~halts (TM_from_str "1RB0RA_0LC1LE_1LD1LB_0LE0LF_1RA1LE_0LG---_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1101_18 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LD1LB_0LE1LC_1RF0LG_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1101_19 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_0LC0LF_1RA1LE_---0LG_0RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1101_20 : ~halts (TM_from_str "1RB0RA_0LC1RD_1RA1LD_1LE1RF_0LB---_0LG1LF_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1101_21 : ~halts (TM_from_str "1RB0RA_0LC1RF_---1LD_0LE1RE_1LF0LG_1RA1LF_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1101_22 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LC_1LF0LC_1RA1LF_0LG0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1101_23 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE1LE_1RC0LF_0LE0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1101_24 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD0LG_1LE---_1RC0LF_0LB1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
