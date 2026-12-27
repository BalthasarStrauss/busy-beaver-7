(* BEC7_197.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 197) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_197_00 : ~halts (TM_from_str "1RB1LF_1LC0LD_0RE1LD_0LB---_1RA0RE_1LD1RG_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_0LE1RD_0RB---_1LA0LE_1RD1LG_0LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_197_01 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RA0LD_1RE---_1LF0LG_0LC1LE_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_197_02 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1LA0RF_1LG0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1RA0LF_1RG0LB_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_197_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RB_0LE1LD_1LF0LG_1LA1RB_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_197_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RC_0LE1RA_1LD---_1LA1LG_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_197_05 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_1RG1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_1LG1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_197_06 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_0LE0LE_1LF1RG_1RB---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_197_07 : ~halts (TM_from_str "1RB1LG_0LC1LA_1RD1LC_1LB1LE_1RF0LE_0RF0RD_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_197_08 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LD1LC_1LE---_1LA0RA_1RB0RF_1LC0LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat C F F (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_197_09 : ~halts (TM_from_str "1RB1LG_0RC1LE_0RD1LC_1LA1LE_1RF0LE_0RF1RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_197_10 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RB_1LE1LA_---0LF_1RC0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_197_11 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_0LE0RD_1LF0LA_0RG0LC_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_197_12 : ~halts (TM_from_str "1RB1LG_1LC0LA_0LG1RD_1RE1LD_0RF0RE_0LB1RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_197_13 : ~halts (TM_from_str "1RB1LG_1LC1LA_0RF1RD_1RF0LE_1LD1LE_1RB0RC_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_197_14 : ~halts (TM_from_str "1RB1LG_1LC1LF_0RF1RD_1RE1LD_0LB0RE_0LG0RD_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_197_15 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RD0LC_0RD0LE_0RF1LF_0RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_197_16 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0LE_1LF1LC_0LD0RA_1LA1RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_197_17 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RC_1LF1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_197_18 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LF_0LA1LE_0LD1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_197_19 : ~halts (TM_from_str "1RB1LG_1RC0RC_0LD0RB_1LF1LE_1LG1LC_1RC---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_197_20 : ~halts (TM_from_str "1RB1LG_1RC0RD_0RD0RC_1LD0LE_1LF1LA_1RC1RA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_197_21 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD---_0RE1RD_1LF1RE_0LG0LF_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1LD---_0LE1LD_1RF1LE_0RG0RF_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_197_22 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0RC_0LB0LE_1LF1RC_---0LG_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_197_23 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD0LD_1RE1LC_1RF0RE_0LB1RF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_197_24 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD0RC_0LD1RE_0LF---_0RA0LG_1LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD0LC_0RD1LE_0RF---_0LA0RG_1RF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.
