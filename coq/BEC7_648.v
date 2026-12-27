(* BEC7_648.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 648) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_648_00 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1LE0RA_0LC---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_648_01 : ~halts (TM_from_str "1RB0LF_1LB0RC_0RB1LD_1LE---_1RA0LD_1LA0RG_1RF0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_648_02 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RD1LB_1RA0RD_1LB1LF_0LG1RC_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_648_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA0LE_0RF0RF_1LG1RE_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_648_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA1LD_1RE1LG_0RB1RE_1LA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_648_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE1LD_0LB1LB_0RG1RA_1LA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_648_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC0LG_0RB1RA_0RD0LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_648_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LE1LD_1RE---_1LG0LA_1LA1LF_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_648_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0RD_1LA1LD_1LA0RE_1LG1LC_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_648_09 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_0LB1LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_648_10 : ~halts (TM_from_str "1RB0LF_1RC1RB_1RD1LC_0LE0LG_0RE1LA_---1LE_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=00 d1=01 *)
Lemma bec7_648_11 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RA1LB_0RB0LE_1LF1RG_1LE---_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G D B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_648_12 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE0LD_1RA1LB_1LA---_0RB1RA_1LA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_648_13 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_0LE0RD_0RC1LF_0LA---_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_648_14 : ~halts (TM_from_str "1RB0LG_0LC1RB_0LF1LD_1RE1LD_0RC0RE_1LC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_648_15 : ~halts (TM_from_str "1RB0LG_0RC1RC_1RD0RB_1LE1LD_1LA0LF_1RC1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_648_16 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RF1LD_0RD0LE_1RA1LE_1LB---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_648_17 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA1LD_1RE1LB_---0RF_0RE1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_648_18 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_0RF1LE_1LF0LA_0LA1LF_0LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_648_19 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0LB_0RC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_648_20 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_1LB0LF_1LE0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_648_21 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LC0RF_0RG---_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_648_22 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RD1LB_0LE0LG_1RA1LE_1LD0RE_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_648_23 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0RE0LB_1LB0LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_648_24 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE0RE_0LF1LA_0LG---_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
