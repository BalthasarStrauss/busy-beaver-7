(* BEC7_980.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 980) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_980_00 : ~halts (TM_from_str "1RB---_1LC1RB_1RD1LC_1RE0RD_0LF1LC_0LG1LE_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_980_01 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0RC_1LE0LG_0LF1LF_1LA1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_980_02 : ~halts (TM_from_str "1RB---_1LC1RD_1RF1RD_0RE0LC_0RB0RA_1LG1RC_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1LF1LD_0LE0RC_0LB0LA_1RG1LC_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_980_03 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_1RA0RF_1LC0RG_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_1LA0LF_1RC0LG_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_980_04 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RC_1LE0RE_1LF0LE_0RG0LF_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0LD1LC_1RE0LE_1RF0RE_0LG0RF_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_980_05 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LG---_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_980_06 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RD_1LE1RD_0RF0LE_0LD1RG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LD_1RE1LD_0LF0RE_0RD1LG_0LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_980_07 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_1LG1LE_0RE1LF_0LC0RA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_980_08 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LG_0RA0LE_1RA1LF_0LD0LE_1RD1LC") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F B (@nil Sym) (@nil Sym) [1;0] [1;1] [1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_980_09 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RB_0LE0RB_0RF0LE_0LG1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LB_0RE0LB_0LF0RE_0RG1LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_980_10 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LG0LG_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_980_11 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_980_12 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LB_0LF1LA_1RG1LF_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_980_13 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LA_0LE0RC_1LE1LF_0LB0LG_0LB1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_980_14 : ~halts (TM_from_str "1RB---_1RC1RC_1LD1LE_0LG1LC_1RF0LE_0RF0RC_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_980_15 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LG_1LE0RD_0LE1LB_1RG0LC_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0LD0RG_1RE0LD_0RE1RB_1LG0RC_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_980_16 : ~halts (TM_from_str "1RB---_1RC1RG_0RD1RB_0LE0RB_1LF0RE_0RG0LF_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0LD1LB_0RE0LB_1RF0LE_0LG0RF_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_980_17 : ~halts (TM_from_str "1RB0LA_0LC0RC_1LD1LA_0RE---_1RB1RF_1RE1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1RD1RA_0LE---_1LB1LF_1LE1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_980_18 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1RE_1LA1RD_0RB0RE_0LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD1LE_1RA1LD_0LB0LE_0RA0RG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_980_19 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_1RF0LC_1RB0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_1LF0RC_1LB0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_980_20 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RF_0RG0RD_1RE0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LF_0LG0LD_1LE0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_980_21 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_0RD1LE_1LA0RA_---1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_0LD1RE_1RA0LA_---1LG_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_980_22 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1LE_1LA1RF_0RD1LG_1RE0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1RE_1RA1LF_0LD1RG_1LE0LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_980_23 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LE_1RB1RF_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RE_1LB1LF_0RC0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_980_24 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RB_0LF0RF_0RG1RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LB_0RF0LF_0LG1LA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
