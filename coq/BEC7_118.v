(* BEC7_118.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 118) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_118_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE1LF_1RB1LC_---0LA_0LD1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_118_01 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD0LE_0LE1LE_0RF1LC_1LG---_1LA0RA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat G A (@nil Sym) (@nil Sym) [1;1] [0;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_118_02 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LD_1RF0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_118_03 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE1LG_1LF0LD_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_118_04 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE1LG_1RF0LD_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_118_05 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RD1LB_0LE0RG_1LF1LD_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_118_06 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RD1LB_0LE0RG_1LF1RB_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_118_07 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LG0RD_0LE0RG_1LF---_0LC0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_118_08 : ~halts (TM_from_str "1RB0RA_0LC0LD_1RE1LD_0LB1RG_1LF0RE_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_118_09 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_0RB0LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_118_10 : ~halts (TM_from_str "1RB0RA_0LC0LE_1RE1LD_0LC0LB_0LF0RG_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_118_11 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_0RE---_1LF1LE_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_118_12 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0RB_1LF0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_118_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0RB_1RF0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_118_14 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LF0LD_1LE1LG_0LB0LC_1RA1LC_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_118_15 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LD1RD_1LE---_1LF0LC_1RA1LE_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_118_16 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LE0LD_1LB1LD_1LF---_1RA1LE_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_118_17 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE0RE_0LF1LA_0LG---_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_118_18 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RE_0LF1LG_0LG---_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_118_19 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RE1LD_0LC0LG_0LF0RE_1RA1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_118_20 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_1LC---_1RF0LE_0LG1RA_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_118_21 : ~halts (TM_from_str "1RB0RA_0LC1LG_0RE1LD_0LE0LC_0LF---_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_118_22 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LG1LD_1RB1LE_1LF0LE_1LC1LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_118_23 : ~halts (TM_from_str "1RB0RA_0LC1RD_0LD1LC_1RE1LF_1RA1LE_1LG0LB_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_118_24 : ~halts (TM_from_str "1RB0RA_0LC1RF_---1LD_0LE1RD_1LF0LG_1RA1LF_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
