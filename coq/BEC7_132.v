(* BEC7_132.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 132) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_132_00 : ~halts (TM_from_str "1RB1LG_0LC1RA_1LD1RD_1LE1RF_0RC0LE_0RG0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LA_1RD1LD_1RE1LF_0LC0RE_0LG0LA_---0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_132_01 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RF_1LE0LD_1LB1LD_1LG0RF_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_132_02 : ~halts (TM_from_str "1RB1LG_0RC0LG_0LD1RC_1LE0RF_1LB0LF_0RC---_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_132_03 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RE_1LE---_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_132_04 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA0RF_1LE1LD_1RC0LD_0RC1RE_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_132_05 : ~halts (TM_from_str "1RB1LG_1LB1RC_0LD1LC_1RE1LD_0RF0RE_1LA1RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_132_06 : ~halts (TM_from_str "1RB1LG_1LC---_1LF1RD_1RC0RE_1LD0RA_0LD0LG_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1RF1LD_1LC0LE_1RD0LA_0RD0RG_1LE0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_132_07 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_1RE0RD_0LF0LC_0LG1LF_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_132_08 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RF0RD_1LB0LE_0LF0LA_1LD0RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_132_09 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LC_1RE0RD_0LB1LF_0LG1LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_132_10 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RD1RC_0RE0RC_1LF0RE_0LF0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1LD1LC_0LE0LC_1RF0LE_0RF0RA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_132_11 : ~halts (TM_from_str "1RB1LG_1RC0RG_0RD---_0LD0LE_1RA1RF_1LD0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_0LD---_0RD0RE_1LA1LF_1RD0LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_132_12 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0RC_0LB1RB_1LF1RC_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_132_13 : ~halts (TM_from_str "1RB1LG_1RC1LF_1RD0RC_0RE1RC_1LA---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_1LD0LC_0LE1LC_1RA---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_132_14 : ~halts (TM_from_str "1RB1LG_1RC1RD_0RD0LF_1RE1RA_1LC0RB_0LC1LE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LD_0LD0RF_1LE1LA_1RC0LB_0RC1RE_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_132_15 : ~halts (TM_from_str "1RB1LG_1RC1RD_1RD0RF_0RE0RC_1LF0RE_0LF0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LD_1LD0LF_0LE0LC_1RF0LE_0RF0RA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_132_16 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD1RC_1LA0LD_0RF0LC_1RA0RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD1LC_1RA0RD_0LF0RC_1LA0LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_132_17 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD0RA_1LE0RG_0RC0LF_0LE---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RD_1RD0LA_1RE0LG_0LC0RF_0RE---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F E [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=111 *)
Lemma bec7_132_18 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD0RD_1LE0RG_0RA1LF_1LD0LF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD0LD_1RE0LG_0LA1RF_1RD0RF_---1RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A F F (@nil Sym) (@nil Sym) [1;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_132_19 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RD1LB_1RG1RE_0RF0LE_1RC0LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_0LD1RB_1LG1LE_0LF0RE_1LC0RB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_132_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LE0RD_1LB1RF_0LC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RE0LD_1RB1LF_0RC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_132_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1LB1RF_1RG1RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1RB1LF_1LG1LC_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_132_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RF1RG_0LD---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LF1LG_0RD---_1RD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_132_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RF1RG_1LC---_1LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LF1LG_1RC---_1RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_132_24 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_1RB1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_1LB1LC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
