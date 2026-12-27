(* BEC7_848.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 848) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_848_00 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_0RE0RD_0LF1LC_1LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_848_01 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LD1LC_1RB1LF_0LF0RE_0RA0LA_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_848_02 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LC_1RE0RD_1LF0RE_0LB0LA_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_848_03 : ~halts (TM_from_str "1RB0LG_1LC0LA_0LF0LD_0RE1LA_1LB0RE_0RG0RA_1RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_848_04 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RD1LB_1RA0RD_1LF0LG_1RA0LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_848_05 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD1LC_0LE---_1RF0LE_0RF0RG_0RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_848_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_1RE0LE_1LF1RC_1LA1RA_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_848_07 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE1RG_0LA1LF_0LD1LB_1LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_848_08 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1LE---_1RA1LE_0RG0RE_1LF0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_848_09 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LB_1LF---_1RG0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_848_10 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LB_1RA1RG_---0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_848_11 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RF1LD_0LE0LB_1LF1LD_1RA1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_848_12 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE---_1LF0LC_1RG0RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_848_13 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LF0LD_1LE1LG_0LB0LC_1RA1LC_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_848_14 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_1LB0LF_0LE0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_848_15 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RE0LG_1RA1LF_1LE0LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_848_16 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE0LD_0RC1RF_1RB---_1LG0LF_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_848_17 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_0RG0LB_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_848_18 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1RG1RC_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_848_19 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1RG0LF_0LD1RC_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_848_20 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LG_1LE0LC_1RF1LC_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_848_21 : ~halts (TM_from_str "1RB0RA_1LC0LA_1LG0LD_1LE1LB_0LF---_1RG0LG_1RA1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_848_22 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RF_1RA1LE_0RG---_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_848_23 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LE_0LB1RG_0LG0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_848_24 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LE---_0RB0RG_1RA1LF_0LC0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
