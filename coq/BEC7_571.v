(* BEC7_571.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 571) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_571_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RB_1LA1LE_0LF0LC_1LD0LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_571_01 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA0LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_571_02 : ~halts (TM_from_str "1RB1LG_1RC1LB_1RD0RC_1LE1RF_1RE0LF_1LA1RD_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_571_03 : ~halts (TM_from_str "1RB1LG_1RC1RE_0RD0RC_1LA0LA_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LE_0LD0LC_1RA0RA_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_571_04 : ~halts (TM_from_str "1RB1RA_0LC0RB_1RE1LD_1LC0LF_1RA0RB_---0LG_1LB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_571_05 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD0RF_1RE0LG_---1RA_1RC1RF_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD0LF_1LE0RG_---1LA_1LC1LF_0RD1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_571_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LD_1LE1LB_1LF0LC_1LA1LG_0LC---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C B (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_571_07 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LA1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RA1LF_1LG0LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_571_08 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LE1RF_1LD0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RE1LF_1RD0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_571_09 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LF0RA_1RG1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RF0LA_1LG1LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_571_10 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RA1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LA1LF_1LG0LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_571_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RG1RF_1LA0RC_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LG1LF_1RA0LC_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_571_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RG1RF_1RA0RC_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LG1LF_1LA0LC_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_571_13 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LE0RD_1RC0RD_0RB0LF_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1RE0LD_1LC0LD_0LB0RF_0RE1RG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_571_14 : ~halts (TM_from_str "1RB1RA_1RC0RB_0LC1LD_0LE0LA_1LG0LF_---1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_571_15 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RF_0LD1LE_1LB0LE_0RC0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0LF_0RD1RE_1RB0RE_0LC0RE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_571_16 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RC_0LD0LE_1LF0RB_1RA1LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LC_0RD0RE_1RF0LB_1LA1RE_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_571_17 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0RC_0LD1LA_0RG1RF_1RE---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LE_1RD0LC_0RD1RA_0LG1LF_1LE---_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_571_18 : ~halts (TM_from_str "1RB1RC_0LA1RG_1LD0LC_0RF1RE_1LC1RE_0RG1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LG_1RD0RC_0LF1LE_1RC1LE_0LG1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_571_19 : ~halts (TM_from_str "1RB1RC_0LA1RG_1LD0LC_1LE1LC_1RF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_571_20 : ~halts (TM_from_str "1RB1RC_0LC1LG_0RD0LB_1RE0RA_1RF1RE_1LC0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RG_0LD0RB_1LE0LA_1LF1LE_1RC0LE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_571_21 : ~halts (TM_from_str "1RB1RC_0LC1RF_---1LD_1LE0LG_1RB0RA_0RF0RE_1RB0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_571_22 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_571_23 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RD_1LE1LA_0RA1RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LD_1RE1RA_0LA1LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_571_24 : ~halts (TM_from_str "1RB1RC_0RC1RG_1RD1RC_1LE0RB_---1LF_1RD0LF_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_1LD1LC_1RE0LB_---1RF_1LD0RF_1RA0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
