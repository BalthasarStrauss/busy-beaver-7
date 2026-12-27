(* BEC7_1564.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1564) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1564_00 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LG_1RF0RB_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1564_01 : ~halts (TM_from_str "1RB0RA_0LC0LA_1RE1LD_0LE---_1RF0LG_1RA1LF_1LB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1564_02 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RC1LD_0LE0LD_1LF1LB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1564_03 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RD1LD_0LE0LD_1LF1LB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1564_04 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1RC_1RG1LE_0LF---_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1564_05 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RF1LD_0LE---_1LF1LC_1LG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1564_06 : ~halts (TM_from_str "1RB0RA_0LC0RF_0LE0LD_1LE---_1RF1LB_1LG1LB_1RA1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1564_07 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RA1LD_1RE1RF_1RC0LE_0LE1LF_---0RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_1564_08 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RD1LB_1LE1LD_1RF0LE_0LG1RA_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1564_09 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LE1LD_0LE0RF_0LF---_1RA0RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1564_10 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LE0LD_1LC1RG_1LF---_1RA1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0011 *)
Lemma bec7_1564_11 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1LE---_1LF0RF_1RB1LG_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1564_12 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF1RD_1LE1LG_0RB1LC_1RD---_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat D A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_1564_13 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LG1LD_1LE0LF_1RC0LD_1LC---_1RA1LC") c0.
Proof. solve_bec7_vm 1000%N 0%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_1564_14 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LG1LD_1RB1LE_1LF0LE_1LC1LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1564_15 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1LE0LG_1RF1LC_1RA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1564_16 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1LE---_1RE1LF_0LB1RG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1564_17 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD0RE_0LD1LE_0LF---_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1564_18 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LB_1LE0LD_1LF1LC_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1564_19 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LC0LD_0LE0LF_1RA1LF_1LE0LE_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1564_20 : ~halts (TM_from_str "1RB0RA_0RC1LB_0LD0RG_1LE0LC_1LF1LC_1RA1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1564_21 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0LF_1LF---_0RF1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1564_22 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LF1LD_0LE0RF_1LC0LG_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1564_23 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RG0LD_1RE---_1LF0RG_0RF0LB_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1564_24 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB0RA_1RA1LE_0LG0RE_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.
