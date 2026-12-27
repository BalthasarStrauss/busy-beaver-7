(* BEC7_649.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 649) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_649_00 : ~halts (TM_from_str "1RB0RA_0LC1LE_1LD1LC_1RB1LG_1LB1RF_---1RA_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_649_01 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE1LD_1LB1LG_1RA1LE_0LE0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_649_02 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB0RE_1LF1LE_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_649_03 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_0LF0RD_1RB0LG_---0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_649_04 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_0LB0RF_1LA---_1RA1LG_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_649_05 : ~halts (TM_from_str "1RB0RA_0LC1RA_1RB1LD_1LE0LF_1RC0LD_1LC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A B [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_649_06 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1RG0LF_1RC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_649_07 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD1LC_1LE0RG_1RG0LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_649_08 : ~halts (TM_from_str "1RB0RA_0RC0LE_0LD0LF_1LB1LE_1RC0LG_1RA1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_649_09 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0RE_1LE0LD_1LF1LC_1RA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_649_10 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD---_1LE0LD_1LG1LF_1RE0LD_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0011 *)
Lemma bec7_649_11 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD---_1LE1RE_1LA1LF_0LG1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_649_12 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RF1LG_---1LD_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_649_13 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_0LG---_1RF0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_649_14 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RF0RD_1LE1LD_0LB0RG_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_649_15 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LF1LD_0LE---_1LC0LD_1LG0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_649_16 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_0LB1RG_0LG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_649_17 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RG1RD_1RA1LE_---1LF_0LB0RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_649_18 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_0LE1RD_0LF0RB_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_649_19 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE1RB_0RB1LE_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_649_20 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1RD_0LE1LE_0RB1LD_1RA---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_649_21 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1RD_0LE1LD_0RB1LE_0RE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_649_22 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LG0LD_1RE1LE_0LF---_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_649_23 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE0LD_1LB---_0RA1LF_1RA1LF_0LB1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_649_24 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_1RB0LG_1LE0LF_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
