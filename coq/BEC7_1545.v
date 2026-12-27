(* BEC7_1545.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1545) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1545_00 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1LC_0LE0RD_0RC1LF_0RG1LB_0LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1545_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LC_0RE0LD_1RF1RA_1LC1RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RC_0LE0RD_1LF1LA_1RC1LG_1LF0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1545_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0LD0LE_1RA1RF_1LD0RC_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0RD0RE_1LA1LF_1RD0LC_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1545_03 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RG_1LB0LE_1LB1LF_0LB0LA_0RF0RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1545_04 : ~halts (TM_from_str "1RB---_1RC1LG_0RD1RC_1LE0RC_1LF0LB_0LA0LE_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1545_05 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_1RA0LB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_1LA0RB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1545_06 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RE_1LA1RD_1RF0RE_1LD1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0LC_1RD1LE_1RA1LD_1LF0LE_1RD1LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1545_07 : ~halts (TM_from_str "1RB0LA_0LC0RC_1LD1LA_0RE---_1RB1RF_1RE1LG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1RD1RA_0LE---_1LB1LF_1LE1RG_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1545_08 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LD1RC_---1LA_0RG1RF_1LG0RD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RD1LC_---1RA_0LG1LF_1RG0LD_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1545_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA---_0RG1RF_1LB0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA---_0LG1LF_1RB0RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1545_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_0LG0RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_0RG0LD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1545_11 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_1RG0RF_1LA1LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_1LG0LF_1RA1RE_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1545_12 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1LE_1LA1RF_0RD---_1RE0RG_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1RE_1RA1LF_0LD---_1LE0LG_0RF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1545_13 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_---1RF_0LF0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LB_---1LF_0RF0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1545_14 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LD_1RB0RF_1RG0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RD_1LB0LF_1LG0LC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1545_15 : ~halts (TM_from_str "1RB0LA_1LC---_0RF0LD_1RE0LC_1RE1LF_1RC0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0LF0RD_1LE0RC_1LE1RF_1LC0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1545_16 : ~halts (TM_from_str "1RB0LA_1LC---_1RC1LD_0RE0LG_1RF1RE_1LG0RC_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1LC1RD_0LE0RG_1LF1LE_1RG0LC_0LD1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1545_17 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LE0LD_1LA1RG_0RD0RF_0RD---_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_0RE0RD_1RA1LG_0LD0LF_0LD---_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1545_18 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RB1LA_0RF1RE_1RF0RG_1RB1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LB1RA_0LF1LE_1LF0LG_1LB1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1545_19 : ~halts (TM_from_str "1RB0LB_1LC0LB_0RD1LB_1RE1RD_1LC0RF_0RA0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RB_0LD1RB_1LE1LD_1RC0LF_0LA0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1545_20 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RC_0LA1LD_1RG1LF_1LG1LC_0RF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1545_21 : ~halts (TM_from_str "1RB0LB_1RC0RF_1RD0RD_0RE---_1RF0LB_1LG1RE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_1LD0LD_0LE---_1LF0RB_1RG1LE_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1545_22 : ~halts (TM_from_str "1RB0LC_0LA1LB_1LD0RC_0LE1LD_1RF1LG_1RC0RA_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1545_23 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1LE_1RA---_1RG1LA_1LA0RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1545_24 : ~halts (TM_from_str "1RB0LC_1LA---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1RF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
