(* BEC7_556.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 556) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_556_00 : ~halts (TM_from_str "1RB---_1LC1RG_1LE1LD_1RC0LB_1RF0LE_0RF0RG_0LD0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_556_01 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1RE0RE_1LB1LE_1LA1LD_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_556_02 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RC_1LA1LE_1LG1LC_1RC1LE_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_556_03 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LG1RF_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_556_04 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0LG_1RE1LD_0LF0RE_1RD1LC_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_556_05 : ~halts (TM_from_str "1RB---_1RC1RC_1LD1RE_1LA1LD_1RG0LF_0LE1LE_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_556_06 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0RA_1RE1RD_1LF0RC_0RD1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LC_1LD0LA_1LE1LD_1RF0LC_0LD1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_556_07 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LG1LC_1RC1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RG1RC_1LC1LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_556_08 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LG1LC_1RC1RA_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RG1RC_1LC1LA_0RE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_556_09 : ~halts (TM_from_str "1RB---_1RC1RG_0RD1RF_1LE0LA_0LF0RG_0RB1LE_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0LD1LF_1RE0RA_0RF0LG_0LB1RE_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F E [1] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_556_10 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_0RE0LD_0LC1RF_0RB0RA_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_0LE0RD_0RC1LF_0LB0LA_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_556_11 : ~halts (TM_from_str "1RB0LA_0LC---_0RF1LD_1RE0LC_1RG1RC_1RD0RB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LF1RD_1LE0RC_1LG1LC_1LD0LB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_556_12 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RG1LA_1RE0RF_1RF1RC_1RB1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1LG1RA_1LE0LF_1LF1LC_1LB1LE_1RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_556_13 : ~halts (TM_from_str "1RB0LA_0LC1RG_0LF0LD_0LE0RG_0RF---_1LA1LF_1RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_556_14 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RD_1LA1LE_1RF0RE_0RG1RE_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LD_1RA1RE_1LF0LE_0LG1LE_0RD0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_556_15 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1LE_1LA1RD_1LC0RF_---1RG_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1RE_1RA1LD_1RC0LF_---1LG_1LE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_556_16 : ~halts (TM_from_str "1RB0LA_0RC0RB_1RD0RG_1LE1RD_0LF0LE_0RA1LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LB_1LD0LG_1RE1LD_0RF0RE_0LA1RE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E F [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_556_17 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD1RB_0LE---_0RF1LA_1RG0RD_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD1LB_0RE---_0LF1RA_1LG0LD_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_556_18 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA---_1RF0LC_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA---_1LF0RC_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_556_19 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---0LF_1RG1RF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---0RF_1LG1LF_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_556_20 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_0RA1RF_0LF0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_0LA1LF_0RF0LD_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_556_21 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA1RD_0RF0RE_1LD1RA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA1LD_0LF0LE_1RD1LA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_556_22 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF1RB_1RG1LB_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF1LB_1LG1RB_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_556_23 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1LF0RC_1RB1RF_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1RF0LC_1LB1LF_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_556_24 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1LF1RB_1RB1RF_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1RF1LB_1LB1LF_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.
