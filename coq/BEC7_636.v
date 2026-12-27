(* BEC7_636.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 636) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_636_00 : ~halts (TM_from_str "1RB0RF_0LC---_0RD1RC_1LE1RE_1LF1RG_1RC0LF_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0LD1LC_1RE1LE_1RF1LG_1LC0RF_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_636_01 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1RC_1RE0RF_1LA1RB_1LG1RF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0RD1LC_1LE0LF_1RA1LB_1RG1LF_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_636_02 : ~halts (TM_from_str "1RB0RF_0RC0LB_0LD1RE_1LB1RD_1LE1RA_1RD0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_0RD1LE_1RB1LD_1RE1LA_1LD0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_636_03 : ~halts (TM_from_str "1RB0RF_0RC0RB_1RD---_1LE1RD_0LF0LE_1LF1LG_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LB_1LD---_1RE1LD_0RF0RE_1RF1RG_1LA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_636_04 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE---_1LA---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE---_1RA---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_636_05 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE1LA_1RC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE1RA_1LC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_636_06 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RE_1LE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LE_1RE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_636_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_0LE1LB_1LC0LD_0LC0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA0RD_0RE1RB_1RC0RD_0RC0LG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_636_08 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC1LD_1RE1LD_---1RA_1LG1RF_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC1RD_1LE1RD_---1LA_1RG1LF_1RF0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_636_09 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LD1RC_0LE0LD_0RF0LG_1RG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_1RD1LC_0RE0RD_0LF0RG_1LG1LA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_636_10 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_1RE0LG_1LE0RF_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_1LE0RG_1RE0LF_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_636_11 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA1LG_1RA---_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA1RG_1LA---_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_636_12 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE0LG_0RA1RE_1RA---_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE0RG_0LA1LE_1LA---_0LG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_636_13 : ~halts (TM_from_str "1RB0RF_1RC1LE_1RD0RE_1LE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RE_1LD0LE_1RE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_636_14 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD0RB_0LB---_1LA1RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1LD0LB_0RB---_1RA1LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_636_15 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1RG_1LE1RD_1LA0LE_0RA0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD1LG_1RE1LD_1RA0RE_0LA0RD_0RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_636_16 : ~halts (TM_from_str "1RB0RG_0LB1LC_0LD1RF_1LE1RD_0RC0LE_0RA1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_0RD1LF_1RE1LD_0LC0RE_0LA1LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_636_17 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0RD_1LE1RD_0LC0LE_1RA1RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LF0LD_1RE1LD_0RC0RE_1LA1LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_636_18 : ~halts (TM_from_str "1RB0RG_0LC1LA_1LE1RD_1RE0RA_1LF1RE_0RC0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RA_1RE1LD_1LE0LA_1RF1LE_0LC0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_636_19 : ~halts (TM_from_str "1RB0RG_0LC1LD_0RA1RD_1LE1RD_0RF0LE_0LD1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_0LA1LD_1RE1LD_0LF0RE_0RD1LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_636_20 : ~halts (TM_from_str "1RB0RG_0LC1RD_1RB1LC_1RA0LE_1LD1LF_---0LD_0RA1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_636_21 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LA_1LE1RC_1RA0LF_1LD0LF_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RA_1RE1LC_1LA0RF_1RD0RF_0LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_636_22 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD0RE_1LB1RD_---1LF_1RA1RG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD0LE_1RB1LD_---1RF_1LA1LG_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_636_23 : ~halts (TM_from_str "1RB0RG_0RC1RA_0RD1RF_1LE0RD_0LE1LA_0LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_0LD1LF_1RE0LD_0RE1RA_0RB---_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_636_24 : ~halts (TM_from_str "1RB0RG_0RC1RG_0RD1LA_1LE0RC_0LE0LF_1RF1RC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_0LD1RA_1RE0LC_0RE0RF_1LF1LC_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
