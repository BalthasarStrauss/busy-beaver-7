(* BEC7_294.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 294) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_294_00 : ~halts (TM_from_str "1RB0RF_0RC---_0LC0LD_1RE1LD_1RF1RA_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0RC0RD_1LE1RD_1LF1LA_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_294_01 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0LA_1LE1LC_1RF1RA_1LG1RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD0RA_1RE1RC_1LF1LA_1RG1LE_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_294_02 : ~halts (TM_from_str "1RB0RF_0RC0LA_0LD---_1LE0LC_0LF1LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_294_03 : ~halts (TM_from_str "1RB0RF_0RC0LA_0LD---_1LE0LC_1RF1LC_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_294_04 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB1RD_0LF0RA_---1RG_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB1LD_0RF0LA_---1LG_1RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_294_05 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RD_1LE1RA_1RB0LE_---0RE_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1LD_1RE1LA_1LB0RE_---0LE_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_294_06 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE0RB_1RB0LE_1RG0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE0LB_1LB0RE_1LG0LD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_294_07 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE0RD_1RB0LE_1RG0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE0LD_1LB0RE_1LG0LD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_294_08 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1RD_0RE0LC_0RF1RD_1LB1RG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RD1LD_0LE0RC_0LF1LD_1RB1LG_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_294_09 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1LC_1RA1RF_0RG---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1RC_1LA1LF_0LG---_1RA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_294_10 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1LD_1RA0RF_0RG1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1RD_1LA0LF_0LG1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_294_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE---_0LF0LC_0RG0RD_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE---_0RF0RC_0LG0LD_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_294_12 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_---0RA_1RG1RA_1LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_1LG1LA_1RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_294_13 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RD0LD_1LE1RG_0RA0LE_1LG---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_0LD0RD_1RE1LG_0LA0RE_1RG---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_294_14 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RG_0RA0LE_0LD1LC_0RG1RD_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LG_0LA0RE_0RD1RC_0LG1LD_1LC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_294_15 : ~halts (TM_from_str "1RB0RF_1RC0LF_0LC0LD_1RE1LD_---1RA_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RF_0RC0RD_1LE1RD_---1LA_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_294_16 : ~halts (TM_from_str "1RB0RF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_1RG1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_1LG1RG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_294_17 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD1RA_0RE1RG_1LF---_1LB1RF_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_0RD1LA_0LE1LG_1RF---_1RB1LF_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_294_18 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_1LE1RA_1RB0LF_1RB0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_1RE1LA_1LB0RF_1LB0RE_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_294_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LB1RE_1RF0LF_1LF0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_0RB1LE_1LF0RF_1RF0LB_0RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_294_20 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB1RE_1LE1RF_---0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB1LE_1RE1LF_---0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_294_21 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LE1RF_0LB0RD_1RA---_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RE1LF_0RB0LD_1LA---_0LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_294_22 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0RG_0LF1RF_0RA---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0LG_0RF1LF_0LA---_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_294_23 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LC_0RE0RG_0LF1RE_---0RB_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RA0RC_0LE0LG_0RF1LE_---0LB_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_294_24 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0LF0RA_1LB1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0RF0LA_1RB1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
