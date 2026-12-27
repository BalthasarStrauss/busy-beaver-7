(* BEC7_192.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 192) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_192_00 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0LG0RA_1LE1RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0RG0LA_1RE1LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_192_01 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0RG0RA_0LB0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_0RB0RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_192_02 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1RG_0RA1RE_1RA---_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1LG_0LA1LE_1LA---_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_192_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RE1LD_1LA---_0RA0RC_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0LE1RD_1RA---_0LA0LC_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_192_04 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RE_1LC1LA_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LE_1RC1RA_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_192_05 : ~halts (TM_from_str "1RB0RF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_1RG---_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_1LG---_1RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_192_06 : ~halts (TM_from_str "1RB0RF_1RC0RE_1RD1LB_1RE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LE_1LD1RB_1LE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_192_07 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD1RA_1LE1RD_0RC0LE_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD1LA_1RE1LD_0LC0RE_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_192_08 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD1RD_0RA1RE_0LF0LE_0RG1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD1LD_0LA1LE_0RF0RE_0LG1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_192_09 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1RA_0RB1LE_1LD0LE_0RG0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1LA_0LB1RE_1RD0RE_0LG0LA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_192_10 : ~halts (TM_from_str "1RB0RF_1RC1RE_0RD0RF_1LA1RD_0LC---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_0LD0LF_1RA1LD_0RC---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_192_11 : ~halts (TM_from_str "1RB0RG_0LC1RD_0LC1LA_0RE1RG_1RF---_0LD1RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LD_0RC1RA_0LE1LG_1LF---_0RD1LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_192_12 : ~halts (TM_from_str "1RB0RG_0RC0RF_1RD0LD_1LE0LC_1LA1LC_0RA1LA_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_192_13 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RB_1LE0LE_1LF0LD_0RB0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0LB_1RE0RE_1RF0RD_0LB0LA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_192_14 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RF_1LE1LF_1RB0LE_1RA0RD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LF_1RE1RF_1LB0RE_1LA0LD_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_192_15 : ~halts (TM_from_str "1RB0RG_1LC0LC_1LD0LB_0RE0RA_0RF1RE_1LB0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RC_1RD0RB_0LE0LA_0LF1LE_1RB0LE_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_192_16 : ~halts (TM_from_str "1RB0RG_1LC0RA_---0LD_1RE0LB_1LF1RE_0RA0LF_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_---0RD_1LE0RB_1RF1LE_0LA0RF_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_192_17 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LB1RE_1RF---_1LG0RC_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_0RB1LE_1LF---_1RG0LC_0LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_192_18 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LE1RF_1LC0RG_0RE1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RE1LF_1RC0LG_0LE1LB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_192_19 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1LD_1RA1RF_0RA0LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1RD_1LA1LF_0LA0RF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=10 *)
Lemma bec7_192_20 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LD1RC_---0LE_1LG1LF_0LE0LC_1RA0RB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E G (@nil Sym) (@nil Sym) [0;1] [1;0] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_192_21 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1LB_1RF0RE_0LB1RD_1LC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1RB_1LF0LE_0RB1LD_1RC0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_192_22 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1RC_0RE0LD_1LC1RF_0LG0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD1LC_0LE0RD_1RC1LF_0RG0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_192_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_0LG1RD_1LE---_1RA0LF_0LE1LD_0RE1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_192_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LE_1RA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.
