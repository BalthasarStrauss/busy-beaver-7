(* BEC7_1456.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1456) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1456_00 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_1LF0RA_1RA0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_1RF0LA_1LA0LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1456_01 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1LE_1RA0RG_---1RE_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LG_---1LE_1RD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1456_02 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_1RB0RA_0RG1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_1LB0LA_0LG1LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1456_03 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD1RC_0RE0LD_0LB1RA_0RA0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD1LC_0LE0RD_0RB1LA_0LA0LC_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1456_04 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD1RC_1LA0LD_1RA0LG_0RG0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD1LC_1RA0RD_1LA0RG_0LG0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1456_05 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RD_1RE1RD_1LA---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RB_1RD0LD_1LE1LD_1RA---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1456_06 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD0RC_1LA1LE_1RB0LE_0RG0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD0LC_1RA1RE_1LB0RE_0LG0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1456_07 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LB0RE_---1LE_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LD_1RB0LE_---1RE_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1456_08 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD0RE_1LE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1LD0LE_1RE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1456_09 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0LA---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0RA---_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1456_10 : ~halts (TM_from_str "1RB0RG_0RC---_0LC0LD_1RE1RG_0RF1RA_1LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_0RC0RD_1LE1LG_0LF1LA_1RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1456_11 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1LF_1LE0RD_0LE0RC_1LG1RF_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1RD1RF_1RE0LD_0RE0LC_1RG1LF_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1456_12 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0RB_0LD1LE_0LF1LD_1RA0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_1RD0LB_0RD1RE_0RF1RD_1LA0LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1456_13 : ~halts (TM_from_str "1RB0RG_0RC0RB_1RD0RA_1LE1RD_0LF0LE_0RA1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LB_1LD0LA_1RE1LD_0RF0RE_0LA1RD_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1456_14 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA1RC_1RE---_0LF0LF_0LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA1LC_1LE---_0RF0RF_0RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1456_15 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RF_1LE0LC_1RB0LE_1RB1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1LF_1RE0RC_1LB0RE_1LB1LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1456_16 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LE1LD_1LB1RG_0RE0RF_---1RA_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_1RE1RD_1RB1LG_0LE0LF_---1LA_1LD1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1456_17 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE0RD_1RC1LD_0RB0LF_0LE1RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE0LD_1LC1RD_0LB0RF_0RE1LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1456_18 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_0LC1LB_1RF1LC_1RA---_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_0RC1RB_1LF1RC_1LA---_0RF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1456_19 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA---_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1456_20 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LE0LD_1LC1LF_1RA0LF_1LE0RD_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_1456_21 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RD0LB_0LE0RE_1RF1RC_1RA0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RB_1LD0RB_0RE0LE_1LF1LC_1LA0LD_---0RD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat D C (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1456_22 : ~halts (TM_from_str "1RB0RG_1LC1LD_0RE0LD_0LC1RF_1LB0RD_1RE0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_0LE0RD_0RC1LF_1RB0LD_1LE0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1456_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_0RE0LB_1RF---_0RG0RD_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_0LE0RB_1LF---_0LG0LD_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=01 *)
Lemma bec7_1456_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RG1RD_1RC1LE_---0LF_1LD0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LG1LD_1LC1RE_---0RF_1RD0RF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A F D [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.
