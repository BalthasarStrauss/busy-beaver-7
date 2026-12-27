(* BEC7_468.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 468) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_468_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_0LF1RG_0RA1RF_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_0RF1LG_0LA1LF_0LF0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_468_01 : ~halts (TM_from_str "1RB---_1LC1RB_0LG1RD_1LE0RD_0LE0LF_1LA1RC_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RG1LD_1RE0LD_0RE0RF_1RA1LC_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_468_02 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1RA0RF_1RD0RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1LA0LF_1LD0LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_468_03 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RF_0RG1RF_0RD0LB_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LF_0LG1LF_0LD0RB_1RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_468_04 : ~halts (TM_from_str "1RB---_1LC1RC_1LD1RC_0LE0LD_1RF0RC_0RG0RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_1RD1LC_0RE0RD_1LF0LC_0LG0LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_468_05 : ~halts (TM_from_str "1RB---_1LC1RD_1LE0RD_1RA0RB_1LF1RC_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RE0LD_1LA0LB_1RF1LC_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_468_06 : ~halts (TM_from_str "1RB---_1LC1RD_1LG0RB_1LE0RD_0RB0LF_0LG1LB_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_468_07 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0RE1LC_1RA1RF_1RD0RG_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0LE1RC_1LA1LF_1LD0LG_1LB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_468_08 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LD_1LE1RD_1RF0LE_0LG0RA_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RD_1RE1LD_1LF0RE_0RG0LA_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_468_09 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RF_1LE0RD_0LE1LC_1RC0LG_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LF_1RE0LD_0RE1RC_1LC0RG_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_468_10 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_1LE0LD_1RF1LG_0RG1RF_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_1RE0RD_1LF1RG_0LG1LF_1LC0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_468_11 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0RE0LD_0LF0RA_1LG1RD_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0LE0RD_0RF0LA_1RG1LD_0LF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_468_12 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_0RB1RE_1LF1RE_0RG0LF_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_0LB1LE_1RF1LE_0LG0RF_0RE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_468_13 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_0RF0LE_0LD1RG_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_0LF0RE_0RD1LG_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_468_14 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1RF0LE_1LC0RF_1RB1LF_0LE0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_468_15 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RD_1RA0LE_1RF1RE_1LD0LG_0LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_468_16 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_1LE1RD_1LB0LE_0RB0LD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_1RE1LD_1RB0RE_0LB0RD_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_468_17 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RG1LE_1LA0LF_1RB0LG_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_468_18 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LB_0LF0LG_1RD0LG_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_468_19 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE0LF_1LA1LD_0LG0RB_0RC1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_468_20 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RE_1LB0LD_1RA0RC_1LB0LG_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LE_1RB0RD_1LA0LC_1RB0RG_1LB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_468_21 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1RF0LE_0LD1LC_1RA1RG_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1LF0RE_0RD1RC_1LA1LG_0RC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_468_22 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_1RC0RB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_1LC0LB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_468_23 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_1RC1RE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_1LC1LE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_468_24 : ~halts (TM_from_str "1RB0LA_0LB1RC_0RD1RC_1LE1RF_1LA0RA_---1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1LC_0LD1LC_1RE1LF_1RA0LA_---1LG_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.
