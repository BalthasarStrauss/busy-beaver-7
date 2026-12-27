(* BEC7_987.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 987) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_987_00 : ~halts (TM_from_str "1RB0RG_1LC---_0LE1LD_1LC0LB_1RF0LE_0RF0RG_0LA1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_987_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_0LC0RG_1LB1RF_1RC1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LE0RD_0RC0LG_1RB1LF_1LC1LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_987_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_0LE0RC_0RF0LD_1LB0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_0RE0LC_0LF0RD_1RB0LB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_987_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LD_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_987_04 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RD0LB_0LE0RE_1RF1RC_1RA0RD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RB_1LD0RB_0RE0LE_1LF1LC_1LA0LD_---1RD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E B (@nil Sym) (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_987_05 : ~halts (TM_from_str "1RB0RG_1LC1LD_1LA0LC_---1RE_0LA1RF_0RD1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_1RA0RC_---1LE_0RA1LF_0LD1LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_987_06 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB1RE_0RF1RB_1LC0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LB_1RC0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_987_07 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LD_0LC1RF_1LE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RD_0RC1LF_1RE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_987_08 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1RG_---1RF_0RA1LC_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1LG_---1LF_0LA1RC_1LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_987_09 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RB_1RF0LE_0LD1LC_1RC1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0LB_1LF0RE_0RD1RC_1LC1LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_987_10 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LD0RD_0RE1RD_0RF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1RD0LD_0LE1LD_0LF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_987_11 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LA0RD_1LE1RF_1LB0RE_0RG1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_0RA0LD_1RE1LF_1RB0LE_0LG1LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_987_12 : ~halts (TM_from_str "1RB1LA_0LB1RC_1LA0RD_1LD1RE_---1RF_1LG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_1RA0LD_1RD1LE_---1LF_1RG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_987_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RA1RE_1LF0LE_0LG0LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_987_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LA0LF_1LE1LG_1RG1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_987_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1RA0RC_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_987_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LC_1LF0LE_1LG0RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_987_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LE_1LF0LG_1LA1RC_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_987_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RA_1LF0LG_1RC1LB_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_987_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RG_1RD0LF_1LE0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_987_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LF0LG_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_987_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LF1LG_1RA0RC_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_987_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE0LG_1LC1RF_1LC1LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_987_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1RD_1LE0LG_1LA0LF_1LD---_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_987_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LE0LF_1RA0LC_0LD0LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
