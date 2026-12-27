(* BEC7_1326.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1326) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1326_00 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD1LD_1RE1LF_1LG1RB_0LB---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1326_01 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RE0LD_0LB1LF_1RA0LA_---0LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1326_02 : ~halts (TM_from_str "1RB1LG_0RC0LB_0RD0RB_1LE0LG_1LF1RG_1LD---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1326_03 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_0LE0LF_1RE1RC_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1326_04 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0RB_0LE1LC_0LA1LF_1RB---_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1326_05 : ~halts (TM_from_str "1RB1LG_1LB1LC_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1326_06 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_0RD1RE_1LA1LF_1RD0LF_0LC1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1326_07 : ~halts (TM_from_str "1RB1LG_1LC0LF_1LA1LD_1RE1LD_0RF0RE_0LB0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1326_08 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RC1RD_0LD1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1326_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LG1RD_1RE1LD_1RF0RE_0LB1LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1326_10 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1LA_1RE0LE_1LF0RE_0LC1LF_1RF0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1326_11 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB0LE_0LA1LD_1RF1LE_0RB0RF_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1326_12 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0LE_1LF1LC_0LD0RA_0RA1RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1326_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RB_1RC1LE_1LF1LD_---0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1326_14 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LA0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1326_15 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LB1LD_0LG1RE_1RF1LE_1RC0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1326_16 : ~halts (TM_from_str "1RB1LG_1RC1RA_0LD0RD_1LF1LE_1RC0LE_0RB---_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LA_0RD0LD_1RF1RE_1LC0RE_0LB---_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1326_17 : ~halts (TM_from_str "1RB1RA_0LC---_1RC0RD_1LE1RD_1LF0LE_1RG0LF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC---_1LC0LD_1RE1LD_1RF0RE_1LG0RF_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_1326_18 : ~halts (TM_from_str "1RB1RA_0LC0RG_1LD0RC_1LE---_0LF0LE_0RA0RB_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0LG_1RD0LC_1RE---_0RF0RE_0LA0LB_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E F [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1326_19 : ~halts (TM_from_str "1RB1RA_1LC---_1RF1RD_1LE0RD_0LE0LF_1RG1LF_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_1LF1LD_1RE0LD_0RE0RF_1LG1RF_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1326_20 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LD1LB_0RE0RF_0RG1RF_1RA1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RB_1RD1RB_0LE0LF_0LG1LF_1LA1LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1326_21 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RA1LD_1LC0LD_0RG1RF_0RG---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_0LA1RD_1RC0RD_0LG1LF_0LG---_1RD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1326_22 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RF1LD_1LE0LD_0RF0RC_1RG1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_1LF1RD_1RE0RD_0LF0LC_1LG1RA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1326_23 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RA1LD_1LE0LD_0RF0LB_---0RG_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_0LA1RD_1RE0RD_0LF0RB_---0LG_1LB1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1326_24 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA1LD_1LB0RE_1RD1RF_---1RD_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA1RD_1RB0LE_1LD1LF_---1LD_0RB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G B [0] [0] [0;1] [0;1] 5000%N. Qed.
