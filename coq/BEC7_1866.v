(* BEC7_1866.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1866) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1866_00 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0RD_0RE1RG_0LE1LA_---0LA_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LD_1LD0LD_0LE1LG_0RE1RA_---0RA_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1866_01 : ~halts (TM_from_str "1RB1LG_0LC---_1LF0LD_1RE1LD_0RC0RE_0LG1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1866_02 : ~halts (TM_from_str "1RB1LG_0LC---_1RF1RD_1LE0RD_0LE0LC_0RG1RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LF1LD_1RE0LD_0RE0RC_0LG1LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1866_03 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LA1LC_1LE0RD_0RF0LA_1RB0LE_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1866_04 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0RB_0LE1RB_---0LF_1LF1RA_0LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1866_05 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LB_0LF1LC_1LA1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_1866_06 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1RE0LD_0LF1LD_1LA1LE_1LA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1866_07 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RE_1LD0LA_1LE0LF_1RD1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1866_08 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD1LC_1LC0RE_0LA0LF_0LA---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1866_09 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1RC_1LE0RD_0LE0LF_1RA0RC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1LC_1RE0LD_0RE0RF_1LA0LC_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1866_10 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD0RB_1LE1LD_1LA0LF_1RC1LE_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1866_11 : ~halts (TM_from_str "1RB1LG_0RC1RD_0LC1LA_1RE0RE_0RF1RE_1LC0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_0RC1RA_1LE0LE_0LF1LE_1RC0LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1866_12 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RB_0LE0RA_1LF1LA_---1LC_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1866_13 : ~halts (TM_from_str "1RB1LG_1LB1RC_0LF1LD_1RE1LD_1RC0RE_0LA1LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1866_14 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RD1LC_1RE0RD_0LE1LF_0LG0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1866_15 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD1LB_0LF0RE_1LB0RD_0LA---_1LF1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=01 *)
Lemma bec7_1866_16 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD1LB_1LB0RE_1RD0RE_0LA0LC_0LC---") c0.
Proof. solve_bec7_vm 1000%N 0%nat B E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1866_17 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LC1RD_1LF0RE_1LA1RE_1RC1LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RC1LD_1RF0LE_1RA1LE_1LC1RF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1866_18 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_1LD0LE_1RF1LE_1RB0RF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1866_19 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1RA0LE_0RF0RB_1LD0LD_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1866_20 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1RA1LD_0RF0RB_0LD0LD_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1866_21 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LF0LD_0LE0LC_1RF1RA_0RE0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0RF0RD_0RE0RC_1LF1LA_0LE0LA_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1866_22 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RE0LD_1RA0LC_0RF0RE_1LA1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LE0RD_1LA0RC_0LF0LE_1RA1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1866_23 : ~halts (TM_from_str "1RB1LG_1RC---_0LD0RG_1RA1RE_1LF0RE_0LF0LA_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0RD0LG_1LA1LE_1RF0LE_0RF0RA_0LD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1866_24 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD---_0LE0RD_1RF1LB_1RD1LF_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
