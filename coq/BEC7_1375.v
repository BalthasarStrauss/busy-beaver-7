(* BEC7_1375.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1375) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1375_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA1LD_1RD1LB_0RG1RA_1LA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=2 qL=- d1=10 *)
Lemma bec7_1375_01 : ~halts (TM_from_str "1RB0LF_1LC1RA_---1LD_1LE0LF_0RA0LG_1LA0RA_0LA1LB") c0.
Proof. solve_becpos7_vm 1000%N 2%nat A B (@nil Sym) (@nil Sym) [1;1] [1;0] [1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1375_02 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD0RB_1LE1RG_1LA0LE_0RD1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD0LB_1RE1LG_1RA0RE_0LD1RB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1375_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RF1LE_1LG0LA_1RC1LA_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1375_04 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD0LA_1LE0RC_1LC---_0LB1LG_0LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1375_05 : ~halts (TM_from_str "1RB0LG_0LC0LG_0LD1LB_1LE1LC_1LF---_0RA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1375_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE0RD_1LB1RA_0RD1RE_0RB---_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1375_07 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_1LE1LB_0RB---_0RB1RA_1LA0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1375_08 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RD1LC_1RE0RD_0LB0RD_0LA1LC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1375_09 : ~halts (TM_from_str "1RB0LG_0LC1RG_0LE1LD_1LC---_0LF0RB_1LA1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G B [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1375_10 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1RC_1RE0LE_1LF1LE_1RA---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1375_11 : ~halts (TM_from_str "1RB0LG_1LC---_0RC0LD_1RE1RF_1RC0LE_1RG1LF_1LD1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1375_12 : ~halts (TM_from_str "1RB0LG_1LC0LB_1RD1LA_1RE1LD_0LF0RE_0RC1LC_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1375_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA1LD_0RB1LF_0RC1RA_1LC---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1375_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB0LE_1RF1RC_1LA---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1375_15 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1375_16 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RF1LE_---0LA_0LA0RA_1LD1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1375_17 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0RF_1RB1LD_1RD1RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1375_18 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LD_1RE1LF_1LF0RE_0LC1LA_1LB---") c0.
Proof. solve_bec7_vm 1000%N 4%nat F E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1375_19 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1RE---_1LF1LG_0RC0LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1375_20 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LE1LD_0LC0LG_1LF0RF_1RA1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1375_21 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1RE---_1RA1LE_0LG0RE_1LD1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1375_22 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_0RE1LF_---1LA_0RF0LG_1RB0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1375_23 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LB0LF_1LF---_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1375_24 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC1LF_0RB0LE_1RB0LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
