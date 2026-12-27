(* BEC7_397.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 397) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_397_00 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LC_0RE1RA_1RE1RF_1LB0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RC_0LE1LA_1LE1LF_1RB0LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_397_01 : ~halts (TM_from_str "1RB0RG_0RC0LA_0LD---_1LE0RF_1LF0LE_1RA0LD_1RD1RF") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E G (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_397_02 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD1RF_1LE0RB_1LB1RD_1RA0RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_0RD1LF_1RE0LB_1RB1LD_1LA0LF_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_397_03 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD0LE_1LB1RD_0RF---_1RA1RG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD0RE_1RB1LD_0LF---_1LA1LG_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_397_04 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD0RF_1LE1LD_1RB0LE_1LA---_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD0LF_1RE1RD_1LB0RE_1RA---_1LF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_397_05 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_1LE1RA_1RF0LE_0LB1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_1RE1LA_1LF0RE_0RB1LB_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_397_06 : ~halts (TM_from_str "1RB0RG_1LC0LG_0RD0LC_1LB1RE_0RA1LF_1RA1RD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_0LD0RC_1RB1LE_0LA1RF_1LA1LD_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_397_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_0LC1RF_1LB0RD_1LD1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LE0RD_0RC1LF_1RB0LD_1RD1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_397_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB0RE_---1LF_1LA0RA_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB0LE_---1RF_1RA0LA_0LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_397_09 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LE1RF_1LC---_1LD0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RE1LF_1RC---_1RD0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_397_10 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LF_1LE1RD_0RC0LE_0RA0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RF_1RE1LD_0LC0RE_0LA0RC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_397_11 : ~halts (TM_from_str "1RB0RG_1RC0RF_0LD0LC_1RA0RE_1LC1RE_1LD1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_0RD0RC_1LA0LE_1RC1LE_1RD1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_397_12 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD---_1LE0RD_0LE0LF_1RB1LF_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LA_1LD---_1RE0LD_0RE0RF_1LB1RF_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_397_13 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0RB_0LE1LE_1LA1LE_0LA0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_397_14 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD1RF_0LD1LE_---1LB_1RC0RA_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD1LF_0RD1RE_---1RB_1LC0LA_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_397_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE0LF_1LD1LG_1LD0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_397_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE0LD_0LE1LF_1LG1RC_1RA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_397_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LB0RE_0LF1LE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_397_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LE0LF_1RA1LG_0LD0LA_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_397_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA0LD_1LE1RD_0LC0LF_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_397_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_0LF0LG_1RC---_0RD1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_397_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LE_1RA0LF_1LG1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_397_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LC0LE_0LF0LG_1RC---_0RD1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_397_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LE_1LF0LG_1LA0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_397_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_0RA---_1RA0LG_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
