(* BEC7_893.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 893) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_893_00 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LD1RC_0RE0LD_1LF1RE_1LA1LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RD1LC_0LE0RD_1RF1LE_1RA1RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_893_01 : ~halts (TM_from_str "1RB0RC_1LC1RB_0LD0LC_0RE0LB_1RF0RG_0RA0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_0RD0RC_0LE0RB_1LF0LG_0LA0RE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_893_02 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LD1RC_0RB0LD_1RC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LE_1RD1LC_0LB0RD_1LC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_893_03 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RF0RD_1LE1RD_0LB0LE_1RA1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LG_0LF0LD_1RE1LD_0RB0RE_1LA1LC_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_893_04 : ~halts (TM_from_str "1RB0RC_1RC0RB_0LD1RC_1LG1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_893_05 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LD0RA_1LB0RE_0LF0LE_1LB1LG_0LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_893_06 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_---1LC_1LB0RG_0RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_893_07 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE1LG_1RB0LE_---1RA_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE1RG_1LB0RE_---1LA_0LG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_893_08 : ~halts (TM_from_str "1RB0RD_1RC---_0RD0RE_1RE1RD_1LF1RC_0RA1LG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_0LD0LE_1LE1LD_1RF1LC_0LA1RG_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G F [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_893_09 : ~halts (TM_from_str "1RB0RD_1RC0LB_0LA0RC_1LE0LD_1LF---_1RG1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=001 *)
Lemma bec7_893_10 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD1RA_0LG0LE_1LF0LE_1RB1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD1LA_0RG0RE_1RF0RE_1LB1RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_893_11 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD1LA_1RF1LC_1LE0LC_---0RG_0RE0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_893_12 : ~halts (TM_from_str "1RB0RD_1RC0RG_0RD0RA_1RE0RE_1LF1RD_1LB0LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LG_0LD0LA_1LE0LE_1RF1LD_1RB0RF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_893_13 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LG_1RF0LD_1LA0LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_893_14 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1RE1LF_0LD---_1LG0RG_1RB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_893_15 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD---_1LE0RA_0LF0LE_1LG0LB_1LA0LD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F D (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_893_16 : ~halts (TM_from_str "1RB0RE_0LB0LC_1RD1LG_1LE1RA_1RF1RE_1LB0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0RC_1LD1RG_1RE1LA_1LF1LE_1RB0LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_893_17 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RF0RF_0LG1RE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LF0LF_0RG1LE_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_893_18 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RC_0RA0LD_1LF1LB_1LG---_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LC_0LA0RD_1RF1RB_1RG---_1RB1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_893_19 : ~halts (TM_from_str "1RB0RE_0RC1RB_0LD1RG_1RE1LF_1LD0RF_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_0RD1LG_1LE1RF_1RD0LF_1LB0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_893_20 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD---_1LA0LD_1LD1RE_0RG1LF_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LF_0RD---_1RA0RD_1RD1LE_0LG1RF_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_893_21 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD---_1RA1LD_1RF1RE_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD---_1LA1RD_1LF1LE_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_893_22 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE1RD_1LA1LB_1RG0RF_1RC---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1LE1LD_1RA1RB_1LG0LF_1LC---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_893_23 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE0LD_1LB0LD_0RF0RB_1RG1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE0RD_1RB0RD_0LF0LB_1LG1RC_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_893_24 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA1LC_1RB1RF_0RG0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LA1RC_1LB1LF_0LG0RA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
