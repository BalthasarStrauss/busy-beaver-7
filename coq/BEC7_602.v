(* BEC7_602.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 602) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_602_00 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RE_1RB0LE_---1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LE_1LB0RE_---1LG_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_602_01 : ~halts (TM_from_str "1RB0RD_1LC1RD_---0LD_1RE0RB_1LF1RE_0RG0LF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LD_---0RD_1LE0LB_1RF1LE_0LG0RF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_602_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LA1RC_1LE1RD_1LA0LE_0RC1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_0RA1LC_1RE1LD_1RA0RE_0LC1LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_602_03 : ~halts (TM_from_str "1RB0RD_1RC0RG_0RD0RF_1LE1RD_0LA0LE_1LA1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LG_0LD0LF_1RE1LD_0RA0RE_1RA1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_602_04 : ~halts (TM_from_str "1RB0RD_1RC1LD_0LA0RC_1LE1RF_1LF---_1LB0LG_0LB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_602_05 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD0RB_---1LE_0LE1LF_1LA1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_602_06 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RD1LB_0RA---_0RF1RF_1RG1RE_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RB_1LD1RB_0LA---_0LF1LF_1LG1LE_1RC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_602_07 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0RC_0LD1LE_1RF0RG_0RD1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0LC_0RD1RE_1LF0LG_0LD1LA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_602_08 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LB_1RA0LC_0RA0RF_---1RD_1RB0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_602_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_0LF---_0RG1LF_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_0RF---_0LG1RF_1LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_602_10 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA1RG_1RF---_1RA0RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA1LG_1LF---_1LA0LG_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_602_11 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LC_1RE0LC_1RE0RF_1RA1RD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1RC_1LE0RC_1LE0LF_1LA1LD_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=3 qL=- d1=010 *)
Lemma bec7_602_12 : ~halts (TM_from_str "1RB0RF_0LC1LA_1LD1RC_1LE1LB_0RA0LD_0RG1RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RA_1RD1LC_1RE1RB_0LA0RD_0LG1LE_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 3%nat A C (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [0;1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_602_13 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RF_1LE0LD_1LF0LB_1RC1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1LF_1RE0RD_1RF0RB_1LC1LA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_602_14 : ~halts (TM_from_str "1RB0RF_0RC1LC_0RD1RC_1LE---_1LA---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RC_0LD1LC_1RE---_1RA---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_602_15 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE---_1RB0LE_1RG0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE---_1LB0RE_1LG0LE_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_602_16 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1LD_1RA0RG_0LC---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1RD_1LA0LG_0RC---_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_602_17 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LD_1LE0LC_1RA1LD_1LC0RA_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D F B [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_602_18 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD1RC_0RE0LD_0LB1RA_0RA0RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD1LC_0LE0RD_0RB1LA_0LA0LC_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_602_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_1RE1RB_0RF---_1LE1RG_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_1LE1LB_0LF---_1RE1LG_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_602_20 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_0RA1RA_1RG---_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_0LA1LA_1LG---_1RB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_602_21 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1LG_0RA1RE_1RA---_0RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1RG_0LA1LE_1LA---_0LG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_602_22 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE1LE_0RC1LA_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE1RE_0LC1RA_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_602_23 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0LD0RA_0RG1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RD0LA_0LG1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_602_24 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LE1LD_0LB0LB_1RA1LG_0LD0RA_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.
