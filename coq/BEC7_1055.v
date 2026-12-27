(* BEC7_1055.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1055) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1055_00 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LE1LD_0RE---_1RF1LC_1LA0LC_1LF0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1055_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1RE0LD_0LF1LG_1LA1LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1055_02 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_1RE0RD_0LF1LG_0LA1LE_0RB0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1055_03 : ~halts (TM_from_str "1RB1LF_1LC1LG_1LE0LD_0RD0RB_1RA0LF_---1LA_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1055_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1LG_1RE1LD_1LE0LA_0LD---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1055_05 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0RG_1LE---_1LF1RG_1LA0LF_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LC_0LD0LG_1RE---_1RF1LG_1RA0RF_1LE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1055_06 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RG_0RE1RC_1LF0RE_0LF0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LC_1LD1LG_0LE1LC_1RF0LE_0RF0RA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1055_07 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RE_1LA0LD_1RB0RF_1RC1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LE_1RA0RD_1LB0LF_1LC1LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1055_08 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD1LC_0LB0RD_0LF0RB_1LG0LA_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1055_09 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1LC_0LB0RD_0LA0LG_---0LE_0RG1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1055_10 : ~halts (TM_from_str "1RB1LG_0LC---_1RE1LD_0LB0LG_1RF1LE_0LC0RF_1RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1055_11 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LF1LD_1LE---_0LB0LG_1RB0RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1055_12 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD---_1LE0RF_0LA1LC_0LA0LE_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1055_13 : ~halts (TM_from_str "1RB1LG_0RC0RE_0RD---_0RE0RC_1LE0LF_0LG1LA_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1055_14 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA0RB_1RD1LE_0LF0LA_0LD---_0LA0RE") c0.
Proof. solve_bec7_vm 1000%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1055_15 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD---_1LE0RD_0LE1RF_0LG0RA_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD---_1RE0LD_0RE1LF_0RG0LA_0LE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1055_16 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RB_0LE0RB_1LF1LA_---1LC_0LA1RF") c0.
Proof. solve_bec7_vm 1000%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1055_17 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1RA1LD_0RF0RB_0LD0LE_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1055_18 : ~halts (TM_from_str "1RB1LG_1LC0RG_1RD1LC_1RE0RD_0LF0LB_0LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1055_19 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RD1LC_1RE0RD_0LE1LF_0LG0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1055_20 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LG1RB_1RE1LD_0RF0RE_0LB0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1055_21 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LC_1RE0RD_0LB0LF_0LG0RG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=01 *)
Lemma bec7_1055_22 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_0LE1RD_1LB1RF_1RE---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_0RE1LD_1RB1LF_1LE---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1055_23 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE0LD_1LB0LD_---0RF_0LG1RC_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LE0RD_1RB0RD_---0LF_0RG1LC_0LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1055_24 : ~halts (TM_from_str "1RB1LG_1RC---_0RD---_1RE0RC_1LF1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0LD---_1LE0LC_1RF1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
