(* BEC7_2002.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2002) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2002_00 : ~halts (TM_from_str "1RB0LE_1LB1LC_1RD0LC_0RD0RA_1LF---_0LG1LE_0LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2002_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1LD_1LE1LG_1LA1LE_0RB1RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2002_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1LD_1RE1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2002_03 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RC1LD_1RA1LB_1LA1LF_1LA---_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2002_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RA0LA_1RF1LG_0RG---_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2002_05 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_1RF1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2002_06 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_2002_07 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RC_0LA1RC_1LG0RF_1LB0LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2002_08 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LD0RC_0LE1LD_1RF1LG_1RC0LC_---1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_2002_09 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD0RB_1LE1LE_1LA0LD_1LC0LG_1LC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2002_10 : ~halts (TM_from_str "1RB0LF_1LC---_1LD1RC_0LE0LD_1RF0RG_1RE0RA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1RD1LC_0RE0RD_1LF0LG_1LE0LA_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2002_11 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RD1LB_1RE0RD_1LA1RG_1LG0LB_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2002_12 : ~halts (TM_from_str "1RB0LF_1LC1LC_0LD0RC_1RE1LA_1RC1LE_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_2002_13 : ~halts (TM_from_str "1RB0LF_1RC---_0LD1RD_0RB1LE_0RE0LA_0LE1LG_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2002_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF0LD_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2002_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1RE_1LA0LG_1LE1LE_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2002_16 : ~halts (TM_from_str "1RB0LG_0LB1LC_0LD1LC_1RE1LE_1RF1LA_1LC0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2002_17 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE0LD_1LB0RA_1LA---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2002_18 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LA0LB_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2002_19 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LE1LA_1RF---_1LB0RF_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2002_20 : ~halts (TM_from_str "1RB0LG_0LC1LD_1RD1LA_1RE0LB_0RF---_0LB0RE_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2002_21 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1LG_1RE1LD_0LF0RE_1RD1LA_1LF0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_2002_22 : ~halts (TM_from_str "1RB0LG_0RC1RE_0RD---_0RE1RE_1RF0RF_1LG1RE_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_0LD---_0LE1LE_1LF0LF_1RG1LE_0RA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2002_23 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RB_1LE0LE_---0LA_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2002_24 : ~halts (TM_from_str "1RB0LG_1LB0RC_0LF1LD_1RE1LD_0RC0RE_1LC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
