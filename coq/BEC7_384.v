(* BEC7_384.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 384) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_384_00 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA1RG_1LE1RD_0LA0LE_1RF1RB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA1LG_1RE1LD_0RA0RE_1LF1LB_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_384_01 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RF1RD_1LE1RD_1LC0LE_1RG0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_1LF1LD_1RE1LD_1RC0RE_1LG0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_384_02 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LC_1RA1LE_1RE0LA_0LA0LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_384_03 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RG_0RE1RC_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LG_0LE1LC_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_384_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RG_1LE1LD_1RE1RA_1LA0LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_384_05 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD0RG_0RE---_1LF0RE_0LF1LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LC_1LD0LG_0LE---_1RF0LE_0RF1RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_384_06 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD---_0RE---_1LA0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD---_0LE---_1RA0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_384_07 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_0LE0LG_1RF---_1RB1LF_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_384_08 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LG1LD_0LE---_1RA1RG_1RB0RF_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_384_09 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RB_1RE1RA_0LF1RB_1RG0LF_0LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_384_10 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LE1LF_---0LF_1RC1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_384_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RA_1LF1LE_0LF0LF_1LA0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_384_12 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LE_1LE1RB_0LF1RE_---0LG_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_384_13 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0RE_0RF1RE_---1RD_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0LE_0LF1LE_---1LD_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_384_14 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_1RF1LF_1RG1LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_1LF1RF_1LG1RF_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_384_15 : ~halts (TM_from_str "1RB1RA_0RC1LG_1RD---_1LE1RD_0LF0LE_0RA0LG_1LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RG_1LD---_1RE1LD_0RF0RE_0LA0RG_1RF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_384_16 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RB1LD_0LB0LG_1RF1LE_0RA0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_384_17 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0LE1LF_1RE0RA_---1LG_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0RE1RF_1LE0LA_---1RG_0LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_384_18 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0LD1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0RD1LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_384_19 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RB1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LB1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_384_20 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG1LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG1RE_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_384_21 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RA1RF_1LG0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1RG0LC_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_384_22 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RG1LD_1RB0LD_1LC1RF_1LA0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LG1RD_1LB0RD_1RC1LF_1RA0LC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_384_23 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_384_24 : ~halts (TM_from_str "1RB1RA_1LC1LB_0LF1RD_0LB0LE_---1LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
