(* BEC7_1276.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1276) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1276_00 : ~halts (TM_from_str "1RB1RA_0LC1RE_0LF1LD_1RE1LC_---0LD_1RG0LF_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1276_01 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA1LD_1LB0RE_1RD1RF_---0RD_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA1RD_1RB0LE_1LD1LF_---0LD_0RB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1276_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC0RB_1RF0LG_1RG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC0LB_1LF0RG_1LG---_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1276_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RA1RF_1LD1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1LA1LF_1RD1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1276_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RA1RF_0RG1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LA1LF_0LG1LC_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1276_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RD1RF_0RA1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LD1LF_0LA1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1276_06 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_---1RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_---1LG_0RD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1276_07 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_---1RG_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_---1LG_1LC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1276_08 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0LD1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0RD1LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1276_09 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1LA1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1RA1LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1276_10 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG1LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1276_11 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LF_1RD0RG_1LE1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RF_1LD0LG_1RE1RD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1276_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1RG0RF_1RG---_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1LG0LF_1LG---_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1276_13 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_0LC0LD_0RG1RF_0RG---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_0RC0RD_0LG1LF_0LG---_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1276_14 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LG_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1276_15 : ~halts (TM_from_str "1RB1RB_0RC---_1LD0RC_0LD0LE_0LF0RA_1RF0RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC---_1RD0LC_0RD0RE_0RF0LA_1LF0LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1276_16 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA1RD_1LE0RD_0LE0LC_---1RG_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1LA1LD_1RE0LD_0RE0RC_---1LG_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1276_17 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RF_0RE1RG_0LC1RE_1LB0RF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LF_0LE1LG_0RC1LE_1RB0LF_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1276_18 : ~halts (TM_from_str "1RB1RD_1LC---_1RA1LB_0RA0LE_1RE0LF_1RG1LF_1LD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1276_19 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LC_0RF1RE_1LB1RE_0RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RC_0LF1LE_1RB1LE_0LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1276_20 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LC0LD_0RE0LA_1RF0LG_1LA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_0RC0RD_0LE0RA_1LF0RG_1RA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1276_21 : ~halts (TM_from_str "1RB1RD_1RC---_0LD1LE_0RF0LC_1LD0RG_1RG0RA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0RD1RE_0LF0RC_1RD0LG_1LG0LA_1LE0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1276_22 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RA_0RE1RA_1LF0RE_0LF0LG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1LD0LA_0LE1LA_1RF0LE_0RF0RG_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1276_23 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LF0LF_0LG1LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1276_24 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD1RF_0RG1LE_1RC0LE_1LF0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD1LF_0LG1RE_1LC0RE_1RF0LB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.
