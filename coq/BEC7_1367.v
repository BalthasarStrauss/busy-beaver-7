(* BEC7_1367.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1367) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1367_00 : ~halts (TM_from_str "1RB1LF_0RC1RB_0LC1RD_0LE---_0RG1RF_1LA0RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_0RC1LD_0RE---_0LG1LF_1RA0LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1367_01 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0RB_1LE1LA_0LG1LD_0LA---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1367_02 : ~halts (TM_from_str "1RB1LF_0RC1RE_0RD1RA_1LA1LG_1RD1RB_0LA0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_0LD1LA_1RA1RG_1LD1LB_0RA0RF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1367_03 : ~halts (TM_from_str "1RB1LF_1LB1LC_0LD1RA_0LE1LD_1RF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1367_04 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_1RE0RA_1RA1LA_1LC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1367_05 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1RG1RF_1LE0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1LG1LF_1RE0LB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1367_06 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1LC_1RE0RD_1LA0LC_0LG1RF_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_1367_07 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RE_1LB0LB_1RA0LF_0LG0RC_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1367_08 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LC1LD_0LF0LE_1RA---_1LG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1367_09 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RA_1LG1LE_0LF0RD_1LA0LD_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1367_10 : ~halts (TM_from_str "1RB1LG_0LC1LC_1LD0LB_0LE---_1RF0RE_1RA0LF_1RE1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1367_11 : ~halts (TM_from_str "1RB1LG_1LB1RC_1RD1LC_1RE0RD_0LE1LF_0LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1367_12 : ~halts (TM_from_str "1RB1LG_1LC---_1LD1RC_0LE0LD_1RE0RF_1LD0RA_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1RD1LC_0RE0RD_1LE0LF_1RD0LA_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1367_13 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD1LC_0RE0RD_1LA1LB_0LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1367_14 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD1LC_1RE0RD_0LE1LF_0LG1RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1367_15 : ~halts (TM_from_str "1RB1LG_1LC0LG_---0LD_1RE1LB_1RF1LE_0LD0RF_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1367_16 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LD0LC_0RE1RA_---0LF_1RF0RA_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1RD0RC_0LE1LA_---0RF_1LF0LA_0LF0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1367_17 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RA---_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LA---_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1367_18 : ~halts (TM_from_str "1RB1LG_1LC1RG_---1RD_1RA1RE_1LF1RE_1LA0LF_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LG_---1LD_1LA1LE_1RF1LE_1RA0RF_0LD0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1367_19 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RF_---1LE_0LC1LB_1LG0RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1367_20 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LC0LD_1LE1RA_---1RF_0RG1RF_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1367_21 : ~halts (TM_from_str "1RB1RA_0LC0RB_1RE1LD_1LC0LG_1RA1LF_1LB1RB_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1367_22 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1RD_1LE1RF_1RB0LE_0LA0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LB_1RD1LD_1RE1LF_1LB0RE_0RA0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1367_23 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1LD_1LF0RE_0RD1RD_0LG0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1RD_1RF0LE_0LD1LD_0RG0RA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1367_24 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0LE0RD_1RF0LE_1RG---_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
