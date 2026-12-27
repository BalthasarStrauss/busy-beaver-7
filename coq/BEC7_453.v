(* BEC7_453.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 453) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_453_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_1RG1RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_1LG1LB_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_453_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RC_1LA1RF_1LD0LE_1RD1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LC_1RA1LF_1RD0RE_1LD1RC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=01 *)
Lemma bec7_453_02 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD0LG_1LA---_0RF0RE_1LG1RE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD0RG_1RA---_0LF0LE_1RG1LE_0RC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E C A [0;0] [1;1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_453_03 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD1LF_0LA0RD_1LB---_1LC0LG_0LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_453_04 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD1LB_1RA0RD_1LA0LF_1LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_453_05 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_1RA1LB_1LA1LE_0RB1RA_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_453_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LB_0RD0RB_0LF1RE_---1LG_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_453_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RE_1RA1LD_0RG0RF_0LC0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LE_1LA1RD_0LG0LF_0RC0LB_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_453_08 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RE_1RA1LD_0RG0RF_0LG0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LE_1LA1RD_0LG0LF_0RG0LB_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=11 *)
Lemma bec7_453_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RC_1RF1LE_0LE1LA_0RG0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LC_1LF1RE_0RE1RA_0LG0LB_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_453_10 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD---_0LB0RD_1RG1LF_1LE1RA_0RF0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_453_11 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1LE0LA_0LF0LG_1LA1LA_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_453_12 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LF_1LA0RC_0LB1LD_0RB---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RF_1RA0LC_0RB1RD_0LB---_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=11 *)
Lemma bec7_453_13 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA1LC_1RG0RE_0LF0RD_1LE0LC_1RE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat C D G [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_453_14 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1LC_1RB1LA_1RB0RE_1LC0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_453_15 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RD_1LE1RA_1RB0LE_---1RG_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD1LD_1RE1LA_1LB0RE_---1LG_0LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_453_16 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD0RB_1LE1LE_1LA0LB_1LC0LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_453_17 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LC_0LE---_1RF0RC_1LA0LC_0RB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_453_18 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_1RG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_453_19 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0RC_0RE1LE_0LA1LE_1LC1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_453_20 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RA_1RE---_1LF1LA_1LA1LE_0RB1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_453_21 : ~halts (TM_from_str "1RB0LF_1RC1LA_0LD1RG_1LF1RE_0RD1RC_0LA1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0RD1LG_1RF1LE_0LD1LC_0RA1RB_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_453_22 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RE1LE_0LA0RD_1LG1LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_453_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LB_1RF0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_453_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LG_1LB0LB_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
