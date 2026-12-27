(* BEC7_535.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 535) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_535_00 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1RA0RF_1RD0RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1LA0LF_1LD0LG_0LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_535_01 : ~halts (TM_from_str "1RB---_1LC1RB_1LA0LD_0LE1LD_1RF0LE_0RF0RG_1LB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_535_02 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0RB_0RF1RE_0RG0LA_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0LB_0LF1LE_0LG0RA_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_535_03 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RF_1RG1RF_0RD0LB_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LF_1LG1LF_0LD0RB_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_535_04 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LB_1RE0LF_0RB0RE_0LG1LG_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_535_05 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RF_0LB0RE_0RA1LF_1LB0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LF_0RB0LE_0LA1RF_1RB0LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_535_06 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LG_0LB0RE_0RD1LF_1LB0LA_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_535_07 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0LC_1RE1LD_1RA0RF_0RG1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0RD0RC_1LE1RD_1LA0LF_0LG1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_535_08 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0LB_1RE1RC_1LF1RE_0LG0LF_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_0LD0RB_1LE1LC_1RF1LE_0RG0RF_0LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_535_09 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RA_1LE0LD_0LF0RG_1RG0RA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LA_1RE0RD_0RF0LG_1LG0LA_1LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_535_10 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE1RD_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_1RE1LD_0LF0RE_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_535_11 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RF_1LE1RD_1LF0LE_0RF1RG_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LF_1RE1LD_1RF0RE_0LF1LG_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_535_12 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1RC_1LE0RG_0RF0LE_1LA1LD_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD1LC_1RE0LG_0LF0RE_1RA1RD_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_535_13 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_1LE1RD_1LB0LE_0RB1LD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_1RE1LD_1RB0RE_0LB1RD_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_535_14 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LG0LF_1RE1LG_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_535_15 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RF1LE_1LA1LF_1RG0LD_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_535_16 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1RE0RB_0LF0LG_1LA1LD_0LE1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_535_17 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0RF0LE_0LD1RD_1LC0RG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0LF0RE_0RD1LD_1RC0LG_0RF0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_535_18 : ~halts (TM_from_str "1RB---_1RC1RG_0RD1RB_1LE1RC_0LF1LE_0RA0LE_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0LD1LB_1RE1LC_0RF1RE_0LA0RE_0RC0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_535_19 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_1LE0RB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_1RE0LB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_535_20 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_1RB1RF_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_1LB1LF_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_535_21 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_1RF0LE_0LD1LC_1RC1RG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LF_1LF0RE_0RD1RC_1LC1LG_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_535_22 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RG0RD_1LE1RF_1LA1RE_1RC0RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1LG0LD_1RE1LF_1RA1LE_1LC0LF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_535_23 : ~halts (TM_from_str "1RB0LA_0LC1RF_---1LD_1LE0LD_1RB1LG_0RF0RE_0LB0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_535_24 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RD_1LA1RE_1LF0RG_0RC1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LD_1RA1LE_1RF0LG_0LC1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.
