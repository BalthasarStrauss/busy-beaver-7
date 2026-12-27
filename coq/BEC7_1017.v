(* BEC7_1017.v — 17 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1017) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1017_00 : ~halts (TM_from_str "1RB1RF_1RC1LF_0LD0RC_0RB1LE_0RE0LA_1LB0LG_0LF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=00 d1=1 *)
Lemma bec7_1017_01 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LC0RD_1LE1RD_1LA0LG_1LC0RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RC0LD_1RE1LD_1RA0RG_1RC0LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1017_02 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0RD_0RB1LE_0LF0LE_0RG1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0LD_0LB1RE_0RF0RE_0LG1LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1017_03 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0RB_1LA0RE_---1LA_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0LB_1RA0LE_---1RA_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1017_04 : ~halts (TM_from_str "1RB1RG_0LC---_1LE1RD_0RB0RG_1LF1RE_0RC0LF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1RE1LD_0LB0LG_1RF1LE_0LC0RF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1017_05 : ~halts (TM_from_str "1RB1RG_0LC1LB_1LE1LD_0LB---_1LF1LB_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1017_06 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RF_1LE1RD_0RC0LE_1RD0RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LF_1RE1LD_0LC0RE_1LD0LG_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1017_07 : ~halts (TM_from_str "1RB1RG_0RC0RG_0RD0RB_0LE1RF_1LE0LF_0LA1LF_0LF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1017_08 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1RB_0LF0LE_0RG1LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_1RE1LB_0RF0RE_0LG1RD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1017_09 : ~halts (TM_from_str "1RB1RG_1LC0LB_0LE1LD_1LB1LB_1RF0LE_0RF0RA_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=3 qL=- d1=010 *)
Lemma bec7_1017_10 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RA1LD_1RB0LB_---1LF_0RD0RA_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_1LA1RD_1LB0RB_---1RF_0LD0LA_0LC0RC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 3%nat C B (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1017_11 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LE1RD_---0RE_1RF0LE_0RB1RF_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1RE1LD_---0LE_1LF0RE_0LB1LF_1RF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1017_12 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1LD_1RF1LC_0LD0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1RD_1LF1RC_0RD0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1017_13 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_1RF1LE_0LE1LD_1RC0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD0LA_1LF1RE_0RE1RD_1LC0LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1017_14 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD1RC_1LE1RA_1LF1LF_0RD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LE_1LD1LC_1RE1LA_1RF1RF_0LD0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1017_15 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD1LD_0RE1LD_1RA0LF_0LD---_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1RD1RD_0LE1RD_1LA0RF_0RD---_0LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1017_16 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD0RF_1LG1LE_1RC0LE_1RA---_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD0LF_1RG1RE_1LC0RE_1LA---_1LD0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
