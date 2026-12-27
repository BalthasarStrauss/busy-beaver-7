(* BEC7_1736.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1736) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1736_00 : ~halts (TM_from_str "1RB0RA_1LB1LC_0LD1RF_1RE1LD_1RD1RF_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1736_01 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RG---_0LE0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1736_02 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_0RE1LF_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1736_03 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_0RE1RF_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1736_04 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_1RF1RG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1736_05 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB1LF_1RA1LE_0RG---_0RE0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1736_06 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LG0LD_1LE0RB_0RB1LE_1RA1LF_1RD---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1736_07 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG0LD_0RE---_1LF---_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1736_08 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB0LG_1RA1LE_---1RA_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1736_09 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RG1LD_0RE---_---1LF_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1736_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LD1LC_1RD1LE_---1LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1736_11 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_0RB---_1RF1LE_1RE1RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1736_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE---_1LC0LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1736_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0RE---_0LF1LE_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1736_14 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE1RF_0RB1LE_---1RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1736_15 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LE0LD_0LE0RB_1LF0LG_1RD1LB_1LC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1736_16 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LB0LD_1RA1LD_0LF0RB_1LG---_0LF0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1736_17 : ~halts (TM_from_str "1RB0RA_1LC1LD_1LF1LD_0LE0RG_1LB0LD_1RA1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1736_18 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RF0LD_1LE1RA_1LC0LG_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1736_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LB_1LE0LD_1LF1LG_1RB1LD_---0RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1736_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0LB_1LC0LE_1RA1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1736_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_1RC0LE_1LC0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1736_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF1LD_0LE0LG_1LC0LD_1RA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1736_23 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LF0LD_0RE1LE_0LC1LG_1RE1LC_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1736_24 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LE1LG_1RF1LC_0LC0RA_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
