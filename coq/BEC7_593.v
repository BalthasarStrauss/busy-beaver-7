(* BEC7_593.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 593) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_593_00 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LA0RD_0RC1RE_1RC0LG_---1LC_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_593_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_1RA1LD_0RC0RG_1LA0LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_593_02 : ~halts (TM_from_str "1RB1LF_1LC0RG_0LF0LD_1RE0LD_0RE0RC_1LA---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_593_03 : ~halts (TM_from_str "1RB1LF_1LC1RA_0LD0LC_1RD0LE_0RF1RE_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0RD0RC_1LD0RE_0LF1LE_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_593_04 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LG1RD_1RC1RE_1LA0RC_---1LE_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RG1LD_1LC1LE_1RA0LC_---1RE_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_593_05 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RB_0LG0LE_1LD0LF_1LA0LA_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=001 *)
Lemma bec7_593_06 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LG_1LE---_1LA0LF_1LE0LC_0LF0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_593_07 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RB_0LA0LE_0LF0LB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_593_08 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0RC_0RE0RG_1LF0RE_0LF0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LD_1LD0LC_0LE0LG_1RF0LE_0RF0RA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_593_09 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LE1LF_0LC---_1RD0LA_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_593_10 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_1LE0LG_0LC---_1RB1LF_1RF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_593_11 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LE1LD_1LC0LA_0RB0RD_1RB0RF_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_593_12 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LF_1RC1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_593_13 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LD_0LF1LC_1LG0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_593_14 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LD_0LG1LF_0LD---_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_593_15 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LE_0LC---_1RA1LF_1LA1RG_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_593_16 : ~halts (TM_from_str "1RB1LG_1LC---_1RD0LD_1LE0RD_0LF1LE_1RC1LA_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_593_17 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LG1LD_1LE---_1RF0LE_0RF0RA_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_593_18 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RE0RD_0LE0LD_1LF0RA_1LB0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_593_19 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LG1RD_1RE1LD_1RF0RE_0LB1LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_593_20 : ~halts (TM_from_str "1RB1LG_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0LA---_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_593_21 : ~halts (TM_from_str "1RB1LG_1LC1RC_0LG1LD_1RE1LD_1LF0RE_0RB---_0LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_593_22 : ~halts (TM_from_str "1RB1LG_1RC---_0LC1LD_0LG1RE_1RF1LE_1RC0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_593_23 : ~halts (TM_from_str "1RB1LG_1RC0LC_1RD1RC_0RE0RC_1LF0RE_0LF0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RC_1LD1LC_0LE0LC_1RF0LE_0RF0RA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_593_24 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RC_1LF1LE_0LG1RC_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
