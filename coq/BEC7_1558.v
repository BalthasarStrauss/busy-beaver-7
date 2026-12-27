(* BEC7_1558.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1558) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1558_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_0RG0LF_---1LD_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1558_01 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LF_---0LD_1LG0LF_1LA0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1558_02 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1558_03 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA---_1LE0RD_0LE1LA_0RG1LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1RA---_1RE0LD_0RE1RA_0LG1RE_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1558_04 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD0RB_1LE0RD_0LE1LF_1LA1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD0LB_1RE0LD_0RE1RF_1RA1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1558_05 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RE0LC_0RF1RA_1LD0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RD1RC_1LE0RC_0LF1LA_1RD0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1558_06 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_1LA1RG_1LF0RE_0LF0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_1RA1LG_1RF0LE_0RF0RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_1558_07 : ~halts (TM_from_str "1RB1RE_1LC---_0RA1LD_1LC0LD_1LC1RF_1RG0RF_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_0LA1RD_1RC0RD_1RC1LF_1LG0LF_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1558_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RE0LD_0LC1LB_1RB1RF_1RA1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LE0RD_0RC1RB_1LB1LF_1LA1LG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1558_09 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA1RB_0RG0RF_0LD---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA1LB_0LG0LF_0RD---_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1558_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1RC_1LE0LD_0RA1RC_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD1LC_1RE0RD_0LA1LC_0RF0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=01 *)
Lemma bec7_1558_11 : ~halts (TM_from_str "1RB1RE_1LC1LA_1RA0RD_0RC1LB_---0RF_0LG0LF_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C B [0;0] [1;1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1558_12 : ~halts (TM_from_str "1RB1RE_1RC1LC_1RD0RC_0LA1LF_1LA0LD_1LG1LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1558_13 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE1RB_1RB0LE_1LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE1LB_1LB0RE_1RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1558_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0RE0LG_1LB---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0LE0RG_1RB---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1558_15 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE0RF_1RC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE0LF_1LC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1558_16 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_1RB1RD_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_1LB1LD_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1558_17 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RC_0LE0LD_1RE0RF_0LG1RA_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LC_0RE0RD_1LE0LF_0RG1LA_0LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1558_18 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD1RC_1LE0LD_1RA1LG_0RA---_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD1LC_1RE0RD_1LA1RG_0LA---_0LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1558_19 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0RA_0RG1LE_1LD0LF_0LE0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1558_20 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD0RB_1RA0LE_0LD1LC_1RC0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD0LB_1LA0RE_0RD1RC_1LC0LG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1558_21 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RC_1LE0LD_0RA0LD_0RB---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1LC_1RE0RD_0LA0RD_0LB---_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1558_22 : ~halts (TM_from_str "1RB1RG_0LC---_0RE1LD_1LC0LD_1LD0RF_1LG1RC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LE1RD_1RC0RD_1RD0LF_1RG1LC_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1558_23 : ~halts (TM_from_str "1RB1RG_0LC---_1LD1LC_0LE1LG_1RF0LD_0RF1LG_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1558_24 : ~halts (TM_from_str "1RB1RG_0LC1LE_1LE1LD_0LB---_1LF1LB_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
