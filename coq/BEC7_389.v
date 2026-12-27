(* BEC7_389.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 389) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_389_00 : ~halts (TM_from_str "1RB---_1LC1RA_1LD0LC_1RE0LD_0RG1RF_1RC1RG_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD0RC_1LE0RD_0LG1LF_1LC1LG_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_389_01 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RF0RG_1LF1LD_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LF0LG_1RF1RD_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_389_02 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_0LA0RF_1LB0RG_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_0RA0LF_1RB0LG_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_389_03 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1RF_1RG1RF_0RG1LC_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1LF_1LG1LF_0LG1RC_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_389_04 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0RC_1LE0LG_0LF1RE_1LA1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_389_05 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_1RA0RF_1LC0RG_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_1LA0LF_1RC0LG_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_389_06 : ~halts (TM_from_str "1RB---_1LC1RF_1LE0LD_0LC1LG_0RB0LE_0RF1RB_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_389_07 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1LB0LD_0RA0RF_0RG1RC_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_1RB0RD_0LA0LF_0LG1LC_1LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_389_08 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RE_1RE1LG_1LF1RE_0LG0LF_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_0LD0LE_1LE1RG_1RF1LE_0RG0RF_0LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_389_09 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_1LE0LE_0RF0LD_1LA1RG_0RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_1RE0RE_0LF0RD_1RA1LG_0LG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_389_10 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_1LE0RD_0LE1LF_1RC0LG_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_1RE0LD_0RE1RF_1LC0RG_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_389_11 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0RE0LD_0LF1RF_0RG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0LE0RD_0RF1LF_0LG---_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_389_12 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_1LF0LE_0RC0LE_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_1RF0RE_0LC0RE_0LB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_389_13 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE1RD_0RF0LE_0LD1RG_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE1LD_0LF0RE_0RD1LG_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_389_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1LF0LE_0LD1LC_0LA0RG_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_1RF0RE_0RD1RC_0RA0LG_1RD1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_389_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_0RA0LE_0LD1LF_1LE0RB_0RC0RB") c0.
Proof. solve_bec7_vm 1000%N 4%nat E B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_389_16 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1LE1RD_0RC0LE_0LG0RB_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_1RE1LD_0LC0RE_0RG0LB_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_389_17 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RG1RE_1LF0LE_1LA0LG_1RC1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_389_18 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0LC_1RE1LC_0RF1RG_1LF0RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0RD0RC_1LE1RC_0LF1LG_1RF0LG_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_389_19 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0RB_1LE0RD_0LE0LF_1LG0RB_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0LB_1RE0LD_0RE0RF_1RG0LB_1LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_389_20 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RD_0RG1LE_0LF0LE_0RA1LE_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RD1LD_0LG1RE_0RF0RE_0LA1RE_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_389_21 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LE_1RF1LC_0LD0LC_0RA0RF_0RA1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_389_22 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RC_1LE0RC_1RB0LF_0LB1LD_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD1LC_1RE0LC_1LB0RF_0RB1RD_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_389_23 : ~halts (TM_from_str "1RB0LA_0LB1LC_0LD0RE_1LA1RD_0RC0RF_1RG---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_0RD0LE_1RA1LD_0LC0LF_1LG---_1RD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=1 *)
Lemma bec7_389_24 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LD1LD_1RE0RF_1LG1RA_---1LB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1RD1RD_1LE0LF_1RG1LA_---1RB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
