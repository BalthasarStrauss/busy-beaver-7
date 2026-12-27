(* BEC7_1997.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1997) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1997_00 : ~halts (TM_from_str "1RB1RE_1LB1LC_0RD1RC_0RG1RA_1LF0LC_0LF0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1RC_0LD1LC_0LG1LA_1RF0RC_0RF0RA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1997_01 : ~halts (TM_from_str "1RB1RE_1LB1RC_0RG1RD_0LE---_1LF0RE_0LF1LA_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1LC_0LG1LD_0RE---_1RF0LE_0RF1RA_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1997_02 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA0LG_0RE0LF_1RA1RF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1997_03 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD0LC_1LE1LC_0RF0LE_1RA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0RD0RC_1RE1RC_0LF0RE_1LA1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1997_04 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1RC_1LE0LD_0RA0RG_1RA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD1LC_1RE0RD_0LA0LG_1LA0LF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1997_05 : ~halts (TM_from_str "1RB1RF_0LC---_1RA1RD_1LE0RD_0LE1LC_0RG0LA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LA1LD_1RE0LD_0RE1RC_0LG0RA_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1997_06 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RG1LD_1RB0LD_1RF0RE_1RA0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_1LG1RD_1LB0RD_1LF0LE_1LA0LC_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1997_07 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LD1LB_1LE0LB_0RE0RA_0LB---_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1997_08 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD---_1LB0RA_0LB0RA_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD---_1RB0LA_0RB0LA_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1997_09 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE---_1RB0LE_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE---_1LB0RE_1LB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1997_10 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LC1LA_0RE0RG_1LC1RE_1LC0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_0RC1RA_0LE0LG_1RC1LE_1RC0LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1997_11 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0LE0RG_0LE0LA_1LE0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0RE0LG_0RE0RA_1RE0LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1997_12 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE0LC_1RC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE0RC_1LC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1997_13 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LD1LC_1RB0LF_0LA0RE_0LG0LC_---1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat C E C [1;0] [0;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1997_14 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RA0RD_---1LE_1LB1RG_1RD1LB_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_0LA0LD_---1RE_1RB1LG_1LD1RB_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1997_15 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_0LD1RA_0LE1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_0RD1LA_0RE1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1997_16 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC0LD_1LE1LD_0RF1LG_0RA1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC0RD_1RE1RD_0LF1RG_0LA1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1997_17 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC0LD_1RE1LD_1RA0RG_0RC---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC0RD_1LE1RD_1LA0LG_0LC---_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1997_18 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RD0LC_1LE---_1LF1LF_0RB0RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0LD0RC_1RE---_1RF1RF_0LB0LG_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C F [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1997_19 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RE0LD_1LB0LC_1RB1LF_1RG0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_0LE0RD_1RB0RC_1LB1RF_1LG0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1997_20 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1RC_1LA0RG_0LB1LF_---1LB_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD1LC_1RA0LG_0RB1RF_---1RB_1LD1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1997_21 : ~halts (TM_from_str "1RB1RG_0LC0LB_1LD1LB_1RE0LE_0RF0RD_0RG---_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_1RD1RB_1LE0RE_0LF0LD_0LG---_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1997_22 : ~halts (TM_from_str "1RB1RG_0LC0LE_0LE1LD_0LC---_1LF1LC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=10 *)
Lemma bec7_1997_23 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RD1LD_0LE0RF_1LC0LD_1RG---_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LC_0LD1RD_0RE0LF_1RC0RD_1LG---_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0;0] [1;0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1997_24 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RE1LD_1LC0LD_1LF0RB_1RA---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_0LE1RD_1RC0RD_1RF0LB_1LA---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.
