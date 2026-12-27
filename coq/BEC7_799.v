(* BEC7_799.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 799) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_799_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0RC_1LA0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_799_01 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_0LF0LF_1LA0LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_799_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0LE_1LA1LB_1RF1LE_0RC0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_799_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_0RF1LE_0LA0RD_0LD1RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_799_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_1RE0LD_1RF1RC_1LA1RA_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_799_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0LC_---1LF_0LA0RA_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_799_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_1RE1LA_1RF0RC_0LG---_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_799_07 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LA0LE_1LB1RF_1RD1RE_---0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_799_08 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD1LD_1RE1LA_1LF0RE_0LC1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_799_09 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0LE_1LE0LG_1RF0LG_1RA1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_799_10 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RG_1LE0LD_1LF0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_799_11 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1RE---_1LF1LG_0RC1RE_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_799_12 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RD1LB_0LE0RG_1LF1LB_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_799_13 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LD_1LF---_1LG0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_799_14 : ~halts (TM_from_str "1RB0RA_0LC0LG_0LD1LB_1RE---_1LE1RF_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_799_15 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0LC0LD_1LF---_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_799_16 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RD1LB_0LD1LE_1RF---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_799_17 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RE1LD_1LB0RF_1RA1LE_0RD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_799_18 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RA1LD_0LE0LF_0LF---_0RB0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_799_19 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0LD_1LE1RF_1RB1LB_1LG0LF_1RE1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_799_20 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LE1LD_1LB0LG_1RF---_1RA1LG_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_799_21 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LE1LD_1LC1LG_1LF0LE_1RA1LE_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_799_22 : ~halts (TM_from_str "1RB0RA_0LC1RE_1RB1LD_1LC0LF_0RG0RA_1LD0LD_0RE---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_799_23 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1RC1LF_1RD1RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_799_24 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RC_1LD0LE_0LF1LE_1LG0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
