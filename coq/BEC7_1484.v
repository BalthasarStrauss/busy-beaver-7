(* BEC7_1484.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1484) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1484_00 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_---0LE_0LF1RF_1LB0LG_0RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1484_01 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_1RC0LE_1LA0LG_1RC1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1484_02 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RD1LC_1RE0RD_1LF0LC_---1LA_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1484_03 : ~halts (TM_from_str "1RB1LE_0LC0RB_1LD1LB_1RE1LG_1LA1RF_0RB0RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1484_04 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LD1LC_0LE1LG_1LA0RB_1RA1RA_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [1] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0011 *)
Lemma bec7_1484_05 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LD1LA_1RB0RD_1LF0LE_1LC1LG_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1484_06 : ~halts (TM_from_str "1RB1LE_1LC0LE_1LF1LD_0RA---_0LB0RF_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1484_07 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RA_0LE0LA_1RF0LD_0RF1RG_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1484_08 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_0LG0LA_0LF1LA_1LB---_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1484_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1LD_0LE1RD_0LA1LF_---1RG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1484_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LE_1LF1LE_0LC0RA_1RG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1484_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RD_1LA0LE_1LD0LF_0RG0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1484_12 : ~halts (TM_from_str "1RB1LE_1RC0RE_0RD1RA_1LD0RC_0LF1LA_1LG---_0LB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1484_13 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0RC_1LE1RC_0LF---_1LA1LG_0LE0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1484_14 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RD0LA_1LF0LE_1RB1LG_---1RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_1484_15 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD0LA_1LB0RC_---1LF_0RB0LG_0LB1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1484_16 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RC_0LA1LD_1LF1RD_0LG---_0LE1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1484_17 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE1RB_1RD1LF_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1484_18 : ~halts (TM_from_str "1RB1LF_0LC0RC_0LA1RD_1RE---_0RB0RE_0LG1LF_1RB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_1484_19 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LF1LD_1LE1LG_0LB1RA_1LA0RB_0LF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1484_20 : ~halts (TM_from_str "1RB1LF_0LC1LB_1RD1LA_1RE0LG_1LB0RE_1LB0LD_0LB---") c0.
Proof. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1484_21 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LG_1LE0LD_0LF1LC_1LA0RC_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1484_22 : ~halts (TM_from_str "1RB1LF_0RC1RB_0RD1RG_1LE0RD_0LE1LA_0RC1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_0LD1LG_1RE0LD_0RE1RA_0LC1RA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1484_23 : ~halts (TM_from_str "1RB1LF_1LC---_0RC1RD_1LA1LE_1RC0LE_0LG1RF_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1484_24 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RE0LD_0RE1LB_0LF1RA_1LA0RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
