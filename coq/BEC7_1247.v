(* BEC7_1247.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1247) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1247_00 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_0LB0LE_1LA1LF_0RC1RF_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1247_01 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_0RB1RE_1LF1RE_0RG0LF_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_0LB1LE_1RF1LE_0LG0RF_0RE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1247_02 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1LF_0LE0LD_1RE0RB_1RF0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD1RF_0RE0RD_1LE0LB_1LF0LG_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1247_03 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0RE_1LE0RG_1LF0LA_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD0LE_1RE0LG_1RF0RA_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_1247_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0RF0LE_1LD0LD_1RC1RA_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0LF0RE_1RD0RD_1LC1LA_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1247_05 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA0LE_1RF1RF_1LG0LF_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1247_06 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0RC_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1247_07 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1RF_1LA0LG_1LF1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1247_08 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE1RD_1LE0LF_1LA0LG_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1247_09 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE0LF_0RC1LD_0LG0RB_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1247_10 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1LC_1RG0LE_0LD1LF_0LA0LG_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1247_11 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_0LD1LC_0RA---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_0RD1RC_0LA---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1247_12 : ~halts (TM_from_str "1RB0LA_0LC---_0LG1LD_1RE0RF_1LG1RF_0RD0LC_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0RG1RD_1LE0LF_1RG1LF_0LD0RC_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1247_13 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RA1LB_0RA0LE_1RF1LE_0LG0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1247_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_1LG0RD_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_1RG0LD_0LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1247_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LB_1RF0LC_1LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RB_1LF0RC_1RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1247_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RG_---0RF_1RG0RG_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LG_---0LF_1LG0LG_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1247_17 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0LF_1RB0RF_1RG0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0RF_1LB0LF_1LG0LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1247_18 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD0LE_1LA0LE_0RF---_0RD---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD0RE_1RA0RE_0LF---_0LD---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1247_19 : ~halts (TM_from_str "1RB0LA_1LC---_1RG1RD_0RF0LE_1LA1LF_1RC0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1LG1LD_0LF0RE_1RA1RF_1LC0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1247_20 : ~halts (TM_from_str "1RB0LA_1LC1LB_0RE1LD_1LA1RE_1RD0RF_---0RG_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RB_0LE1RD_1RA1LE_1LD0LF_---0LG_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1247_21 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA0RD_0RG1LA_0RF0RC_0LC0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1RA0LD_0LG1RA_0LF0LC_0RC0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1247_22 : ~halts (TM_from_str "1RB0LB_0LC1LE_1LD1RC_---1LA_0LF1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1247_23 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LF1LD_1RE1LD_0RC0RE_0LG1RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1247_24 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_0LC0RF_1RA1LF_---1LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.
