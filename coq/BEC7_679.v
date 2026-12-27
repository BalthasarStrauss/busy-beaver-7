(* BEC7_679.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 679) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_679_00 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RE_0RD1RF_1RG0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LE_0LD1LF_1LG0LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_679_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RF_1LG0RD_---1LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LF_1RG0LD_---1RA_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_679_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_0RD1LE_1LA0RA_---1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_0LD1RE_1RA0LA_---1LG_0RG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_679_03 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD0LE_1LA0RA_0RF1RG_1RE---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD0RE_1RA0LA_0LF1LG_1LE---_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_679_04 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RD_---0RF_0RG0RE_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LD_---0LF_0LG0LE_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_679_05 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LB_1RB0RF_1RG0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RB_1LB0LF_1LG0LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_679_06 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1RB0LB_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1LB0RB_0LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_679_07 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_0RD1RF_1LB0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_0LD1LF_1RB0RC_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_679_08 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_1RF0LC_1RB0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_1LF0RC_1LB0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_679_09 : ~halts (TM_from_str "1RB0LA_1LB1LC_1RD0LA_1RG0RE_---1RF_1RD0RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_1LD0RA_1LG0LE_---1LF_1LD0LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_679_10 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LA0LD_1RA0RB_0RF0RF_1RG---_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RE_0RA0RD_1LA0LB_0LF0LF_1LG---_1LD0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat G A (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_679_11 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LE0LD_1LA1RG_0RD0RF_0RC---_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RE_1RE0RD_1RA1LG_0LD0LF_0LC---_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_679_12 : ~halts (TM_from_str "1RB0LA_1LC0RC_1LD1LA_0RE---_1RG1RF_1RE0RG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1RD1RA_0LE---_1LG1LF_1LE0LG_0RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_679_13 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RF1LA_1RF1RE_0RB---_1LG0RF_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_0LF1RA_1LF1LE_0LB---_1RG0LF_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_679_14 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LF1LA_1RF1RE_1RC---_1LG0RF_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_1RF1RA_1LF1LE_1LC---_1RG0LF_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_679_15 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RD1RC_1LE1RE_1LA0RF_0RE0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_0LD1LC_1RE1LE_1RA0LF_0LE0LG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_679_16 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RC_1LE0LD_0RF0RA_0RG1RE_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LC_1RE0RD_0LF0LA_0LG1LE_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_679_17 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RG_0RF1LE_0RC0LD_1LB---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0LG_0LF1RE_0LC0RD_1RB---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_679_18 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LC0RD_---1LE_1LF1RF_0RB0LE_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LG_1RC0LD_---1RE_1RF1LF_0LB0RE_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_679_19 : ~halts (TM_from_str "1RB0LA_1RC1LG_0RD0RC_0LE0RE_0LF---_0RA0LB_0LA1LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_679_20 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0LE_0RB1LA_1RB0RF_1RG0RC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD0RE_0LB1RA_1LB0LF_1LG0LC_---1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_679_21 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD0LC_1LB0RE_1RF0RG_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD0RC_1RB0LE_1LF0LG_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_679_22 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1LF_1RE0RA_1LC---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1RF_1LE0LA_1RC---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_679_23 : ~halts (TM_from_str "1RB0LB_1LC0LE_1RF0LD_1LA1RD_---1LB_1RG1LF_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_679_24 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LC0LD_0LE1LA_0LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.
