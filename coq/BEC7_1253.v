(* BEC7_1253.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1253) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1253_00 : ~halts (TM_from_str "1RB0RF_0LC---_0LD0LC_1RE1LD_1RF1RA_0RG1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RD0RC_1LE1RD_1LF1LA_0LG1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1253_01 : ~halts (TM_from_str "1RB0RF_0LC0RD_1RD0LB_1LE1RF_0RA0LE_1RG---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_1LD0RB_1RE1LF_0LA0RE_1LG---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1253_02 : ~halts (TM_from_str "1RB0RF_0RC---_1LC1LD_1RD1RE_0RC0RA_1LG0RF_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RC1RD_1LD1LE_0LC0LA_1RG0LF_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1253_03 : ~halts (TM_from_str "1RB0RF_0RC---_1LD---_1LE1LG_1RA0LD_0RA1RE_1LE1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1253_04 : ~halts (TM_from_str "1RB0RF_0RC1LE_0RD1RC_1LE---_1LA1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_0LD1LC_1RE---_1RA1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1253_05 : ~halts (TM_from_str "1RB0RF_0RC1RB_0LD0RB_0LE---_1RF1LC_1LA1LG_1LE0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1253_06 : ~halts (TM_from_str "1RB0RF_1LC---_1RD1LB_0RE0RD_0RF0RA_1LF0LG_0LC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1253_07 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD1RC_0RE0LD_0LB1RA_0RA0RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD1LC_0LE0RD_0RB1LA_0LA0LC_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1253_08 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LD1RC_0RE0LD_0LC0RB_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_1RD1LC_0LE0RD_0RC0LB_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1253_09 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_0RB0LC_1LD0RG_0RA0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_0LB0RC_1RD0LG_0LA0LE_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1253_10 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_0RE0LB_0RF---_1RG0LA_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_0LE0RB_0LF---_1LG0RA_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1253_11 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_1RA0RA_0RG1RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_1LA0LA_0LG1LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_1253_12 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD1RD_0RA1LE_0LF0LE_0RG1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD1LD_0LA1RE_0RF0RE_0LG1RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1253_13 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1RF_1LE1RD_1LA0LE_0RA0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD1LF_1RE1LD_1RA0RE_0LA0RG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1253_14 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RB1LD_1LE1RD_1LC0LA_1RA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1253_15 : ~halts (TM_from_str "1RB0RG_0LC1RA_---1RD_1LE1LF_0RB1RF_1LD0LD_1LB0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1253_16 : ~halts (TM_from_str "1RB0RG_0LC1RC_1LD1RC_1LE0LD_0RE1RF_0RA1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LC_1RD1LC_1RE0RD_0LE1LF_0LA1RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1253_17 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RD0LC_0RE1RE_1RE1RF_1LA---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_1LD0RC_0LE1LE_1LE1LF_1RA---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1253_18 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_0LC1LC_1RF1RG_0RA0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1LE0RD_0RC1RC_1LF1LG_0LA0LD_1LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1253_19 : ~halts (TM_from_str "1RB0RG_1LC1LA_1LD1RC_0RE0LD_1LC1RF_0RA0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_1RD1LC_0LE0RD_1RC1LF_0LA0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1253_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1RE0LB_1RF0LF_0LA0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1LE0RB_1LF0RF_0RA0LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1253_21 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_1RE0RF_1LD0RA_0LA0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_1LE0LF_1RD0LA_0RA0LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1253_22 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB1RE_0LE1RF_0RA---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB1LE_0RE1LF_0LA---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1253_23 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LE1RF_0LB---_1RA0LA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RE1LF_0RB---_1LA0RA_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1253_24 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1RF_0LB1RF_0RA0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1LF_0RB1LF_0LA0LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
