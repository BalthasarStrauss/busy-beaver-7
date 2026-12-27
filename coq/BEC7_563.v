(* BEC7_563.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 563) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_563_00 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RB_1LE0LE_1RF0LD_0RA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LB_1RE0RE_1LF0RD_0LA0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_563_01 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA1RC_1RE1RD_1LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RA1LC_1LE1LD_1RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_563_02 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE0RG_0LA0LE_1LE1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE0LG_0RA0RE_1RE1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_563_03 : ~halts (TM_from_str "1RB0RF_0RC1LF_0LD---_0LE0LD_1RA1LE_0RG1RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RF_0RD---_0RE0RD_1LA1RE_0LG1LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_563_04 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE1LG_1RB0LE_1RG0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE1RG_1LB0RE_1LG0LD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_563_05 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD1RF_1LE1LG_0LF0LE_0RA0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD1LF_1RE1RG_0RF0RE_0LA0RC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_563_06 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE1RC_0LD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE1LC_0RD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_563_07 : ~halts (TM_from_str "1RB0RF_1LC0LG_0RE1RD_---1RC_1LF1RA_1LG1RE_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_0LE1LD_---1LC_1RF1LA_1RG1LE_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_563_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE1LD_1LC0LD_1RB1RE_0RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LE1RD_1RC0RD_1LB1LE_0LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_563_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0LC_1RE0RB_0RG1RB_---1LB_0LF1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_563_10 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1LE_1RA0RG_---1RE_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LG_---1LE_1RA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_563_11 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1LB_1RG0RF_1LE1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1RB_1LG0LF_1RE1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_563_12 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE1RG_---1LF_1RA0RD_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE1LG_---1RF_1LA0LD_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_563_13 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE1RG_---1LF_1RA0RD_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE1LG_---1RF_1LA0LD_0LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_563_14 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RE_0LE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LE_0RE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_563_15 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LD0RB_0RA0LE_0LD1LC_0RG1RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RD0LB_0LA0RE_0RD1RC_0LG1LD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_563_16 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RB_1LE0LE_1RF0LD_1LC0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LB_1RE0RE_1LF0RD_1RC0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_563_17 : ~halts (TM_from_str "1RB0RF_1RC1LE_1RD0RE_1LB---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RE_1LD0LE_1RB---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_563_18 : ~halts (TM_from_str "1RB0RG_0LC0LD_1LE1LD_0LB1LF_1RF1LE_0RA0RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_563_19 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0RC_0LD1LE_1RF1LE_---1RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD0LC_0RD1RE_1LF1RE_---1LA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_563_20 : ~halts (TM_from_str "1RB0RG_0RC1LD_1RD0LC_0RE0RA_1LE1LF_0LB---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RD_1LD0RC_0LE0LA_1RE1RF_0RB---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_563_21 : ~halts (TM_from_str "1RB0RG_1LC0LB_0RA0LD_0LE0LE_0RF---_1RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_0LA0RD_0RE0RE_0LF---_1LG0LF_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_563_22 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_0LC0RA_1LB1RF_1LE1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LE0RD_0RC0LA_1RB1LF_1RE1LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_563_23 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LD1RC_0RE0LD_1LC1RF_0LD0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_1RD1LC_0LE0RD_1RC1LF_0RD0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_563_24 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD0LC_1RE0RF_1RA1RF_0RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LD_1RD0RC_1LE0LF_1LA1LF_0LD0RG_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [0;1;0;0] [0;0;1;0] [1;0;1;1] [0;0;1] 5000%N. Qed.
