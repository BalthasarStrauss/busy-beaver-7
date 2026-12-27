(* BEC7_1084.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1084) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1084_00 : ~halts (TM_from_str "1RB0LF_0LC0LF_1LD1LB_1LE0LB_1RA---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1084_01 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RE1LA_1RE---_1RF0RC_1LG1RF_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_0LE1RA_1LE---_1LF0LC_1RG1LF_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1084_02 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1LE1LB_1RC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_1084_03 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RA1LB_0RA1LE_1RF0LE_0RF0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1084_04 : ~halts (TM_from_str "1RB0LF_0LC1RE_---0RD_1LA1LD_1LA0RE_0LD1LG_1RD0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1084_05 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_1LE1RG_---1LA_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1084_06 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RG_1LE0RA_1RC0LE_1RB0RD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD1LG_1RE0LA_1LC0RE_1LB0LD_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1084_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG1LD_1RB1LB_0RB1RA_1LA1LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1084_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA1LD_1RC1LE_1LC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1084_09 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RA_1RF0LE_1LC0LE_0RC0RG_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LA_1LF0RE_1RC0RE_0LC0LG_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1084_10 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD0RG_1RE0RC_0LA1LB_1LD1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1084_11 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1084_12 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD1RG_1RE1RD_1LA0RD_0LA1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD1LG_1LE1LD_1RA0LD_0RA1RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1084_13 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD1RE_1RE1RG_1LA0RB_0LA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD1LE_1LE1LG_1RA0LB_0RA1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1084_14 : ~halts (TM_from_str "1RB0LG_0LB1LC_1LA0RD_1RC1RE_1RC1RF_0RC---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1RC_1RA0LD_1LC1LE_1LC1LF_0LC---_0RA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1084_15 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD1LC_0LB0RD_0LF1RC_1LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1084_16 : ~halts (TM_from_str "1RB0LG_0RC1RG_0LD---_0LE0LD_1LA1LF_1LC1LE_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G B [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1084_17 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LG1LD_0LE1LB_1LA---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1084_18 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RE0LD_1LB0LC_0RA1RF_1LC1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LE0RD_1RB0RC_0LA1LF_1RC1LC_---0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1084_19 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RE0LD_1LB0LC_---0RF_1RB1RC_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LE0RD_1RB0RC_---0LF_1LB1LC_0LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1084_20 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RE1LD_1LC0LC_0LF0RE_1RA1LA_---0LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1084_21 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1RC_1LE0RC_1RG0LF_0LE1LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1LD1LC_1RE0LC_1LG0RF_0RE1RF_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1084_22 : ~halts (TM_from_str "1RB0LG_1RC0LG_0RD0RF_1RE---_1RF1RE_1LB0RE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RG_0LD0LF_1LE---_1LF1LE_1RB0LE_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1084_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1084_24 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1RD_1LC1LF_0LA---_0LF1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
