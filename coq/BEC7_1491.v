(* BEC7_1491.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1491) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1491_00 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0RD1RE_1LB1LC_0LG0LA_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1491_01 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0RE1LE_1RF1RB_0RE0RG_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0LE1RE_1LF1LB_0LE0LG_1RE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1491_02 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RC0LE_1RE0RF_0RB1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LC0RE_1LE0LF_0LB1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1491_03 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0LE0RG_1RE0RF_1LD1RF_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0RE0LG_1LE0LF_1RD1LF_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1491_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_0LF1RG_0RA1RF_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_0RF1LG_0LA1LF_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1491_05 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_0RF0RF_1RG0LG_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_0LF0LF_1LG0RG_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1491_06 : ~halts (TM_from_str "1RB---_1LC1RB_1RB0LD_1RE1LG_1RF0LE_0RF0RB_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1491_07 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0RC_1LE0LG_0LF1LA_1RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1491_08 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1RC_1LE0LD_0LF0RF_0RA0LC_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1LC_1RE0RD_0RF0LF_0LA0RC_0LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_1491_09 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_1LE0LE_1LF0LF_1LB0LE_0RC0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1491_10 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_0LB0LE_1LA0RF_0RC1RF_1LB1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1491_11 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RA_1RG0LE_1LF0LE_0LC1LG_0RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LA_1LG0RE_1RF0RE_0RC1RG_0LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1491_12 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RG_1RF1LE_0LE1LD_1RC0RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LG_1LF1RE_0RE1RD_1LC0LF_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1491_13 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1RG_1LE0RC_1RA0LF_0LE1LF_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1LD1LG_1RE0LC_1LA0RF_0RE1RF_1LF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1491_14 : ~halts (TM_from_str "1RB---_1RC1LB_0LD1LE_1RA1LC_1RF0LG_0RF0RC_0LE1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1491_15 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1LF_0LB1LE_0RB1LA_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1491_16 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RC_0LD0LE_0RG0LF_1LE1RE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LC_0RD0RE_0LG0RF_1RE1LE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1491_17 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0RB_1LE0RD_0LE0LF_1RB0LG_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0LB_1RE0LD_0RE0RF_1LB0RG_1RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1491_18 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_0LG0LE_0LD0RF_0RC0RA_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_0RG0RE_0RD0LF_0LC0LA_0LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1491_19 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1RB0LE_0LD1LC_0LG1RA_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LG_1LB0RE_0RD1RC_0RG1LA_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1491_20 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_1LE0LD_0LF0RF_0RA0LC_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_1RE0RD_0RF0LF_0LA0RC_0LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=10 d1=10 *)
Lemma bec7_1491_21 : ~halts (TM_from_str "1RB0LA_0LC---_0RG0LD_0RE1LA_1RF0RC_1RG1RE_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LG0RD_0LE1RA_1LF0LC_1LG1LE_0RD1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F A D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1491_22 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LD0RC_1LA1RD_---1RF_1RG0RF_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RD0LC_1RA1LD_---1LF_1LG0LF_1RD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1491_23 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RG1LD_1LA0RB_1RG1RF_0RG---_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LG1RD_1RA0LB_1LG1LF_0LG---_1RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1491_24 : ~halts (TM_from_str "1RB0LA_0LC1LE_0RE0RD_1RE---_1LF1RC_1LG0LG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RE_0LE0LD_1LE---_1RF1LC_1RG0RG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.
