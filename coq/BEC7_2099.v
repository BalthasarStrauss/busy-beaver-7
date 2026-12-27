(* BEC7_2099.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2099) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2099_00 : ~halts (TM_from_str "1RB0LA_0LC0LD_1RG0RD_1LE0RF_1LA1RE_1RC1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RD_1LG0LD_1RE0LF_1RA1LE_1LC1LD_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2099_01 : ~halts (TM_from_str "1RB0LA_0RC---_0RD1RC_1LE1RD_0LF0LE_1RG1LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_2099_02 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RE_1LB1RD_---0RF_1LD0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RB_1RD1LE_1RB1LD_---0LF_1RD0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_2099_03 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD1LF_1RE0RG_---1LC_1RD0LC_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD1RF_1LE0LG_---1RC_1LD0RC_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2099_04 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1LE_1LA1RD_0RF1LB_1LC1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1RE_1RA1LD_0LF1RB_1RC1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2099_05 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA---_0RG1RF_1RB0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA---_0LG1LF_1LB0RC_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2099_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_1LG0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_1RG0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2099_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_0LD0RF_1LA1RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_0RD0LF_1RA1LG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2099_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_0LD1RF_1RB0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_0RD1LF_1LB0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2099_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RF_---0LD_1RG0RA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LF_---0RD_1LG0LA_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_2099_10 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD1RE_1LA0RG_1RB1RF_1LB1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD1LE_1RA0LG_1LB1LF_1RB1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_2099_11 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LG_1RB0RF_1RG0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RG_1LB0LF_1LG0LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2099_12 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1RB0LB_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1LB0RB_0LD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2099_13 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1RB0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1LB0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2099_14 : ~halts (TM_from_str "1RB0LA_1LB0LC_1LA0RD_0RE---_1LC1RF_1LG0RC_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0RC_1RA0LD_0LE---_1RC1LF_1RG0LC_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2099_15 : ~halts (TM_from_str "1RB0LA_1LB1LC_0LD0RE_0RA0LF_1RF1RE_1LG0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0RD0LE_0LA0RF_1LF1LE_1RG0RC_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2099_16 : ~halts (TM_from_str "1RB0LA_1LC---_1LD1RC_1LE0LD_0RF0RA_0RG1RE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1RD1LC_1RE0RD_0LF0LA_0LG1LE_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2099_17 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF0RC_1RB1RF_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF0LC_1LB1LF_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_2099_18 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0RB1RD_1LA0RF_0RE0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1RA1LD_0LB1LD_1RA0LF_0LE0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_2099_19 : ~halts (TM_from_str "1RB0LA_1LC1RG_1LF0RD_0RC0LE_1LD1LC_1LA---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_1RF0LD_0LC0RE_1RD1RC_1RA---_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2099_20 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD1LE_1RG1LA_1LG0RF_---0RD_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LE_1RD1RE_1LG1RA_1RG0LF_---0LD_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2099_21 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RD1LC_0LE0RD_1RC1LA_0LG1LB_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2099_22 : ~halts (TM_from_str "1RB0LB_1RC0LB_1RD0RC_0RE1RE_0LF1LG_1LG---_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2099_23 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0RG_0LF1LE_1LA1LD_1RG---_0LA0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2099_24 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD1LG_1LE0LA_1RB1LD_1RE0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
