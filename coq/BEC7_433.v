(* BEC7_433.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 433) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_433_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LE0RC_0LA1LE_0LG1RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_433_01 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0RC_1LE0LG_1LA---_1RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_433_02 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0LG_1LA1LD_1LA0RE_0LD1LC_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_433_03 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_0LC1LA_1RF---_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_433_04 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_0RE1LA_1RF0LF_1LB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_433_05 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_0RE1LA_1RF1LB_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_433_06 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1LE0LD_1LB0LA_1RC0RF_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_1RE0RD_1RB0RA_1LC0LF_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_433_07 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1LE0LD_1LB0LA_1RC0RF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_1RE0RD_1RB0RA_1LC0LF_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_433_08 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD1LF_1LE---_0LA1LC_1RB1LF_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_433_09 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1RC_1LE0RD_0LE0LF_1RA0RC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA1LC_1RE0LD_0RE0RF_1LA0LC_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_433_10 : ~halts (TM_from_str "1RB0LG_1LC---_0RC0RD_1LF1LE_1RC0LE_1LA1LG_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_433_11 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LD1LE_1RF0LE_0RF1RB_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_433_12 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA1LE_1LF0RD_1LC0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_433_13 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1LC_1LE---_1RF1LE_1RB0RF_0RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_433_14 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LD1LD_1LA0RE_1RD1RF_---1RD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1RD1RD_1RA0LE_1LD1LF_---1LD_0RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_433_15 : ~halts (TM_from_str "1RB0LG_1LC1RC_---1RD_1RB1LE_1RF1RE_1LA0RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_---1LD_1LB1RE_1LF1LE_1RA0LE_0RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_433_16 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0LD_1LF0RE_1RD1RE_1LG1LA_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD0RD_1RF0LE_1LD1LE_1RG1RA_0LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_433_17 : ~halts (TM_from_str "1RB0LG_1RC0LB_1LD1RB_0LB0LE_0RF0LD_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RB_1RD1LB_0RB0RE_0LF0RD_1LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_433_18 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD1RB_1LE---_1LF0RE_0LF0LG_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1LD1LB_1RE---_1RF0LE_0RF0RG_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_433_19 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1LF---_0LA0RA_1LD1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_433_20 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE1LG_1LF0LD_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_433_21 : ~halts (TM_from_str "1RB0RA_0LC0LD_1RE1LD_0LB0RG_1LF---_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_433_22 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LC_1RB1LF_1RA1RE_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_433_23 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LF1LD_1LE---_0LB1RF_1RA1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_433_24 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1LE---_1RA1LE_0LC0RG_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A [1] [0] [1] [1] 5000%N. Qed.
