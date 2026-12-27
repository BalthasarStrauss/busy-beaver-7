(* BEC7_791.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 791) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_791_00 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0LD_1RE1LC_1RB0RE_---0LG_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_791_01 : ~halts (TM_from_str "1RB1LG_0LB1LC_1LD0LA_1RE1LD_0LF0RE_0RD1LA_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_791_02 : ~halts (TM_from_str "1RB1LG_0LC0RF_1RE1LD_1LC1LA_0RF0RE_1LF0LD_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_791_03 : ~halts (TM_from_str "1RB1LG_1LC---_1LD0RC_0LE1LD_1RF1LA_1RC0LC_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_791_04 : ~halts (TM_from_str "1RB1LG_1LC---_1LD1RC_0LE0LD_1RE0RF_1LD1RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1RD1LC_0RE0RD_1LE0LF_1RD1LG_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_791_05 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_1RE0RD_0LF1LC_0LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_791_06 : ~halts (TM_from_str "1RB1LG_1LC0LC_1RD1LC_0RE0RD_1LE0LF_1RD1LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_791_07 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LF1RD_1RE0RD_1RC---_1RG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1RF1LD_1LE0LD_1LC---_1LG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_791_08 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LD0LC_1RD0RE_1LC1RF_0RG0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_0RD0RC_1LD0LE_1RC1LF_0LG0LA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_791_09 : ~halts (TM_from_str "1RB1LG_1RC---_0LD1RB_1LD1RE_1LF0RE_0LF1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0RD1LB_1RD1LE_1RF0LE_0RF1LG_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_791_10 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1LF_1RE1LD_0LC0RE_0LB0LG_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_791_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RB_1LA1LE_0LF0LC_1LD0LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_791_12 : ~halts (TM_from_str "1RB1LG_1RC0RF_0LD0LA_0LE1LD_1RF0LD_1RB0RB_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_791_13 : ~halts (TM_from_str "1RB1LG_1RC0RG_0LD---_0LD0LE_1RA1RF_1LD0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_0RD---_0RD0RE_1LA1LF_1RD0LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_791_14 : ~halts (TM_from_str "1RB1LG_1RC1LB_1RD0RC_0RE0LE_0LF0RB_1LA---_0LD0RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_791_15 : ~halts (TM_from_str "1RB1RA_0LC1LG_1LE1LD_0LB0LC_1RF1LE_0RA0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_791_16 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_1RF1LE_1RG0RG_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_1LF1RE_1LG0LG_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_791_17 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RC_0LD0LE_1RF1LE_1LA0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LC_0RD0RE_1LF1RE_1RA0LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_791_18 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LD1RC_0LE0LD_0RA0LF_1LG0RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LE_1RD1LC_0RE0RD_0LA0RF_1RG0LE_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_791_19 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1LE_0RA---_1LG0RF_0RE1RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1RE_0LA---_1RG0LF_0LE1LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_791_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_0RF1RG_0LA---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_0LF1LG_0RA---_0RD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_791_21 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0RC1RF_1LG0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0LC1LF_1RG0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_791_22 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0RF1RG_---1LG_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0LF1LG_---1RG_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_791_23 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_---1LF_0RG1RF_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_---1RF_0LG1LF_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_791_24 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LF0LD_1LE1RG_0RA0LE_0RC0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1RF0RD_1RE1LG_0LA0RE_0LC0LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.
