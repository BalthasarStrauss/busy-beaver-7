(* BEC7_1735.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1735) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1735_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LD1LE_0LA0LF_0RF1RD_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1735_01 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0LF_1LA1LD_0LE0RB_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1735_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0RC_---1LF_0LA0LE_0LB1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1735_03 : ~halts (TM_from_str "1RB0RA_0LB0RC_1LD0LG_0LE1LF_1RC1LE_1RE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1735_04 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LG_1LF0LD_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1735_05 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1RA1RE_1LF0LG_1RA1LE_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1735_06 : ~halts (TM_from_str "1RB0RA_0LC---_1RE0LD_0RC1LF_1RA0LE_1LG1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1735_07 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RD1LB_0LE0RG_1LF1LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1735_08 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LF1RD_0LE0RF_1LG1LB_1RA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1735_09 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0LC0LB_1RF---_1RA1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1735_10 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LD1LD_0LE1LF_1RA1RC_1LE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1735_11 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE---_1LF0LC_1RG0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1735_12 : ~halts (TM_from_str "1RB0RA_0LC0RB_1LG1LD_0LE0LF_0LF---_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1735_13 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RD0LD_1RA0LE_1RF1LG_0RG---_1LF1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1735_14 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LB_0LF1LB_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1735_15 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0LD_1LE1RF_0LF0LC_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1735_16 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LF1LD_0LE0LG_1RC1LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1735_17 : ~halts (TM_from_str "1RB0RA_0LC1RC_1RB1LD_0LE0LG_1LF0LA_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1735_18 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LD1LC_0LE0RB_0LF1LE_1RG1RD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1735_19 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_0LE0LE_1LF0LC_1RA0RG_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1735_20 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1LG0LF_0LD1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1735_21 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1RA_1RC0LE_1LG1LF_0LD0LF_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1735_22 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD---_1LE0LG_1RF1LC_1RA1LF_0LD0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1735_23 : ~halts (TM_from_str "1RB0RA_0RC1LF_0LD1LG_1RE1RF_0LF1LC_1LB0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1735_24 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0RC_0LE---_1LF0LC_1RA1LE_1RB1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
