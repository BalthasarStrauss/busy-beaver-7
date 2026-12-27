(* BEC7_1283.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1283) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1283_00 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LD_1LE0LD_1LF1LC_1RA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1283_01 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LB1RC_0LE0LF_1RA1LE_0LG1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1283_02 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0RC_0LD1LE_0LF1RA_1RF1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0LC_0RD1RE_0RF1LA_1LF1LD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1283_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RG1LD_0LE---_0RF1LE_0LB0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1283_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1RG_1LF0RD_1LC0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1LG_1RF0LD_1RC0LA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1283_05 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_0LE1LG_1RA1LE_1LF0LE_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1283_06 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RE1LD_0LC0LG_0LB1LF_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1283_07 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LE1LD_0LB0RC_1LF---_1RA1LF_0LD1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1283_08 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG1LD_0LE---_0LF0LE_1RC0LA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1283_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LB_1LE0LG_1LF1LE_1RB1LG_---0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1283_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_0LE0LB_1LF0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1283_11 : ~halts (TM_from_str "1RB0RA_1LC1RE_---0RD_0RE1LE_0LF0LC_1LG0LD_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1283_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RD1LC_1LF1LE_1RB0LF_1RA1LD_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1283_13 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD---_1RE1RD_1LF0RA_0RD1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD---_1LE1LD_1RF0LA_0LD1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1283_14 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LC1LD_1LF1LE_0LB0RG_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1283_15 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LF1LD_1LE---_0LB0LG_1RB1LC_1RC0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1283_16 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1RC_0LE0LD_1RF1LE_1RG1RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LG1LA_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1283_17 : ~halts (TM_from_str "1RB0RB_0RC1RE_0LD0RC_1LA---_1LF0RE_0LG1LF_0RD0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1283_18 : ~halts (TM_from_str "1RB0RB_1LC0RE_---1RD_1RE1RD_1LF0RD_1RA0LG_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_---1LD_1LE1LD_1RF0LD_1LA0RG_0RF1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1283_19 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RA1RD_1LF0RE_0RD---_0LF1LC_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1LA1LD_1RF0LE_0LD---_0RF1RC_1RF1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1283_20 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RD1RE_0RA0RF_1LB1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0LD1LE_0LA0LF_1RB1RG_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1283_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LA1LE_1RG1RF_0RC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RA1RE_1LG1LF_0LC0LE_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_1283_22 : ~halts (TM_from_str "1RB0RB_1RC1LE_1RD0RA_1LE1RA_0LG0LF_1LB0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_1LD0LA_1RE1LA_0RG0RF_1RB0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1283_23 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0RF_1RF1LE_1LD0LE_---0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LA_0RD0LF_1LF1RE_1RD0RE_---0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1283_24 : ~halts (TM_from_str "1RB0RC_0LA---_0RD1RC_1LE1RD_0LF0LE_1RG1LF_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
