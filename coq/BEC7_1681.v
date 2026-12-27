(* BEC7_1681.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1681) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1681_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_0RE0LD_1LC1RF_0RB1RF_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_0LE0RD_1RC1LF_0LB1LF_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1681_01 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1LA_1LB0LG_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1681_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_0RE0LD_0LC1RF_1LG1RD_1LA0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1681_03 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_1RG0LE_1LA1LF_0LG0LF_0RE1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1681_04 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE0LF_1LA1LD_1LG0RB_0RE0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1681_05 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RC_1LE0LE_1LA1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1681_06 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_0LF1LC_0RA0LE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_0RF1RC_0LA0RE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1681_07 : ~halts (TM_from_str "1RB0LA_0LB0RC_1RD---_1LE1RG_1RF0LF_1LA1RF_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0LC_1LD---_1RE1LG_1LF0RF_1RA1LF_0LD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1681_08 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RD0RB_1LE0RF_1LA1RE_---1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_0LD0LB_1RE0LF_1RA1LE_---1LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1681_09 : ~halts (TM_from_str "1RB0LA_0LC1RG_0LD1LC_1RE1LA_1RF0RA_0LE0RF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1681_10 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD---_1LE0RG_1LA1RF_1LG0LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD---_1RE0LG_1RA1LF_1RG0RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1681_11 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LC_1LA1RE_1LB0RF_1RG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RC_1RA1LE_1RB0LF_1LG0LA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1681_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LF_0RF0RD_1RG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RF_0LF0LD_1LG0LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1681_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RD_0LD1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LD_0RD1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1681_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RF_0LG0RD_---1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LF_0RG0LD_---1RA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_1681_15 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA1RG_0RF1RB_1LC0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1LE_1RA1LG_0LF1LB_1RC0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1681_16 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1LB0LB_0RG1RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1RB0RB_0LG1LB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1681_17 : ~halts (TM_from_str "1RB0LA_1LC0LD_---1LA_0RE1RD_0RG1RF_1LG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_---1RA_0LE1LD_0LG1LF_1RG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1681_18 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LE0LD_1LA1RE_1RD0RF_0RD1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_0RE0RD_1RA1LE_1LD0LF_0LD1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1681_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RC_1RB1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LC_1LB1LG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1681_20 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RE0RE_1RF1RG_0LC0LF_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LE0LE_1LF1LG_0RC0RF_1LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1681_21 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RA_1LE0LD_1LA0RF_0LA1RG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LA_1RE0RD_1RA0LF_0RA1LG_1LE0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1681_22 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RC_0LE0RE_0LF1RB_1RB1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1681_23 : ~halts (TM_from_str "1RB0LB_0LC1RD_1LA1LB_0LE0LA_1LD0RF_0RG---_0RE1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat B G G (@nil Sym) (@nil Sym) [0;0;1] [0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1681_24 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_1LB1LC_1RA1LF_---1LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.
