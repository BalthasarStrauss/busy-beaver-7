(* BEC7_1520.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1520) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1520_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1RC_1LE0LD_0RA1LC_1LA0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1LC_1RE0RD_0LA1RC_1RA0LG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1520_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RA1LD_1LE1LB_0LC0LG_1RD0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LA1RD_1RE1RB_0RC0RG_1LD0LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1520_02 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE1RD_1RC0RD_0RB0LE_0RG1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE1LD_1LC0LD_0LB0RE_0LG1RD_0RD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1520_03 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_0LF---_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_0RF---_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1520_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RD0LC_1LB1RD_1RB0RA_1LA1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0LD0RC_1RB1LD_1LB0LA_1RA1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1520_05 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RG_0LE1LD_1RF0LD_1RA0RC_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LG_0RE1RD_1LF0RD_1LA0LC_0LC1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1520_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LD0RB_0RA0LE_0LD1LC_0RG1RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RD0LB_0LA0RE_0RD1RC_0LG1LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_1520_07 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD---_1RF0LE_1LD1LE_0LG0RG_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD---_1LF0RE_1RD1RE_0RG0LG_1LA1LD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat F D (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1520_08 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD0RD_---1RE_1LB1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LF_1RD0LD_---1LE_1RB1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1520_09 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RC_1LE0LD_1RA0RF_1LB1LD_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LC_1RE0RD_1LA0LF_1RB1RD_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1520_10 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD1RD_1LB1RE_0RF1RE_0LB0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD1LD_1RB1LE_0LF1LE_0RB0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1520_11 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RC_0LD1LE_1RD1LA_0RB0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0LC_0RD1RE_1LD1RA_0LB0LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1520_12 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0RC_0LD0LE_1LF1LA_1RA---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD0LC_0RD0RE_1RF1RA_1LA---_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1520_13 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1RC_0RE0LD_0LC1RF_0RG0RA_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RD1LC_0LE0RD_0RC1LF_0LG0LA_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1520_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RD1RC_1LE---_1LF1RA_1LG0LG_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LD1LC_1RE---_1RF1LA_1RG0RG_0LE0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1520_15 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_0LC0RA_1LB1RF_1RC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LE0RD_0RC0LA_1RB1LF_1LC0RE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1520_16 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE0RB_1RF1RA_0RA0LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE0LB_1LF1LA_0LA0RB_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1520_17 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE0RF_1RD1RF_0LA0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE0LF_1LD1LF_0RA0RG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1520_18 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1LD_---1RF_0RA0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1RD_---1LF_0LA0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1520_19 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LC_0LE0LF_1RF1LC_0RA0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1LD0RC_0RE0RF_1LF1RC_0LA0LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1520_20 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_1RF0RA_1RD---_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_1LF0LA_1LD---_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1520_21 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RC_0LE0LD_1RE0RF_1LD0RG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LC_0RE0RD_1LE0LF_1RD0LG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1520_22 : ~halts (TM_from_str "1RB0RG_1RC0RC_0LD0RB_1RA1LE_1RF0LE_1LD0RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LC_0RD0LB_1LA1RE_1LF0RE_1RD0LD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_1520_23 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD0RA_1LE1RA_0LG0LF_1LB0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1LD0LA_1RE1LA_0RG0RF_1RB0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1520_24 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RC_0LD0LE_1LA0LF_0RG1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0LC_0RD0RE_1RA0RF_0LG1RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
