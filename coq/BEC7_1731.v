(* BEC7_1731.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1731) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1731_00 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LG0LF_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1731_01 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB0RE_1LF1RE_1LG0RG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1731_02 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LA_0LF0LB_1RE1LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=001 *)
Lemma bec7_1731_03 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1RC_1LE0RB_1LC0LF_0LA0LG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1LD1LC_1RE0LB_1RC0RF_0RA0RG_0RE1RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B G G (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1731_04 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RC_0RE0LD_0LF1RF_0RG0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LC_0LE0RD_0RF1LF_0LG0LA_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=10 *)
Lemma bec7_1731_05 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RF_1LE0LE_1LF1LD_0RB1RD_0LA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E G G [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1731_06 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RE_1LA1RD_1RF0RG_1LD0RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0LC_1RD1LE_1RA1LD_1LF0LG_1RD0LC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1731_07 : ~halts (TM_from_str "1RB0LA_0LC---_1RG1LD_0RE0RF_1LC1RF_0RD0LB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1LG1RD_0LE0LF_1RC1LF_0LD0RB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1731_08 : ~halts (TM_from_str "1RB0LA_0LC0RD_0RG1LA_1RE1LD_1RF1RC_1RB1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_0LG1RA_1LE1RD_1LF1LC_1LB1LE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1731_09 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RG_1LE1RD_0RF0LE_1LD0RA_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LG_1RE1LD_0LF0RE_1RD0LA_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1731_10 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RD_1LA1RE_1RF0RG_0RC1RF_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LD_1RA1LE_1LF0LG_0LC1LF_0LE0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1731_11 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RE_1LA1RD_1RF0RE_1LB1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LE_1RA1LD_1LF0LE_1RB1RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1731_12 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1LE_1LE0RF_1RD0LC_1LA1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1RE_1RE0LF_1LD0RC_1RA1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1731_13 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1RD_1LA1RE_1RF0RG_0RC1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD1LD_1RA1LE_1LF0LG_0LC1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1731_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RD_1RE1RF_1LE1LA_0RG0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LD_1LE1LF_1RE1RA_0LG0LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1731_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LC_1LA1RE_1RB0RF_1RG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RC_1RA1LE_1LB0LF_1LG0LA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1731_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RE_1RB1RF_0LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LE_1LB1LF_0RD0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1731_17 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RE_1RF0LD_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LE_1LF0RD_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1731_18 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD1RG_1RE0LD_0RF1RE_1LC0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD1LG_1LE0RD_0LF1LE_1RC0LA_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1731_19 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RD_---0RF_1RG0RF_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LD_---0LF_1LG0LF_1RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1731_20 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA1RD_0RF0RE_0LB1RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA1LD_0LF0LE_0RB1LA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1731_21 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0LF_0RC1RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0RF_0LC1LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1731_22 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0RA_1LE1RD_1LF0LE_1RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0LA_1RE1LD_1RF0RE_1LC0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1731_23 : ~halts (TM_from_str "1RB0LA_1RC1RD_0RD---_0LE0RF_1LD1LG_0RA0RD_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1731_24 : ~halts (TM_from_str "1RB0LB_0LC0LG_1LE1LD_0LB---_1RF1LE_0RA0RF_1LF0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
