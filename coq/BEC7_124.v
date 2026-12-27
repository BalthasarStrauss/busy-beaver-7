(* BEC7_124.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 124) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_124_00 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB1LE_0RE1RF_0RA---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB1RE_0LE1LF_0LA---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_124_01 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LC_1RF0LD_0RA---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RC_1LF0RD_0LA---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_124_02 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LC_0RE0RG_---1RF_0LA1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RA0RC_0LE0LG_---1LF_0RA1LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_124_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0LD0RF_1RE0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0RD0LF_1LE0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_124_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE1LD_1LE1RD_0RB0LE_---0RA_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE1RD_1RE1LD_0LB0RE_---0LA_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_124_05 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RB_1RE0LD_1LF0LA_1RA0LC_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LB_1LE0RD_1RF0RA_1LA0RC_0LF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_124_06 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RB_1RE0LD_1LF0LG_1RA0LC_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LB_1LE0RD_1RF0RG_1LA0RC_0LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_124_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LD1LE_1LB0LC_1LF1RA_1LC---_0RA1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_124_08 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD0RG_1LB1LE_1LB1LF_0LB---_0RA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_124_09 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD---_1LE1RD_0LF0LE_1RA1LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD---_1RE1LD_0RF0RE_1LA1RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_124_10 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0LC_1LE1LB_0LB1LC_---1RA_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1LD0RC_1RE1RB_0RB1RC_---1LA_0LE0RG")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=01 *)
Lemma bec7_124_11 : ~halts (TM_from_str "1RB0RG_1RC1LE_0LD0RG_1LA1LD_1LB1RF_1LE0LF_---0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat E G G [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_124_12 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD0RB_0RF0LE_0LD1LC_---1LA_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD0LB_0LF0RE_0RD1RC_---1RA_0RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_124_13 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RG_0RE1RG_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0LG_0LE1LG_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_124_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0RD1LE_0LF---_1LG0LF_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_124_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE1LG_0LG0LF_---1RG_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_124_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LC0LF_0LF1LE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_124_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1RA0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_124_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1RD0LF_---1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_124_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_1LC0LF_0LG0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_124_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RD0LE_1LA0LF_0LG1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_124_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_0RD1LF_0LG0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_124_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LD_1LA0LF_1LG1LD_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_124_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RD1LD_1RB0LE_1LG0LF_0RC1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_124_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_1RE0LF_1RB1RD_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
