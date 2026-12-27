(* BEC7_355.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 355) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_355_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1RF_0LE0RA_0RA0LD_0RC1RG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD1LF_0RE0LA_0LA0RD_0LC1LG_0RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_355_01 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1RD_1RC0LD_0LF1LB_1LB1LD_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LE1LD_1LC0RD_0RF1RB_1RB1RD_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_355_02 : ~halts (TM_from_str "1RB---_0LC1LB_1RE0LD_1LA0LG_1RF0RA_0RA0RF_0RD0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_355_03 : ~halts (TM_from_str "1RB---_0LC1RE_1RD1LC_0RE0RD_1LF1RE_1LA0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_355_04 : ~halts (TM_from_str "1RB---_0RC---_1LD1RC_1RE0LG_1LF0RE_0LF0LG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC---_1RD1LC_1LE0RG_1RF0LE_0RF0RG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_355_05 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RA_1LE1RD_0LF0LE_0RA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LA_1RE1LD_0RF0RE_0LA0RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_355_06 : ~halts (TM_from_str "1RB---_0RC1RE_0RD1RB_1LD0LA_0RB1RF_1LG1RF_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_0LD1LB_1RD0RA_0LB1LF_1RG1LF_1RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_355_07 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RG_0LE0LD_0RA0LC_0RG1LC_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LG_0RE0RD_0LA0RC_0LG1RC_0LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat A C (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_355_08 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE0RA_1RA0LF_0LE1RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_1RE0LA_1LA0RF_0RE1LD_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_355_09 : ~halts (TM_from_str "1RB---_1LC0LE_0RD1LD_1LA0LG_1RF1LE_0RB0RF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_355_10 : ~halts (TM_from_str "1RB---_1LC0RA_0RE1RD_1LE1RD_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LE1LD_1RE1LD_0LF0RE_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_355_11 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1RD_1LE1RD_0RF0LE_0LC1RC_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1LD_1RE1LD_0LF0RE_0RC1LC_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_355_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_0RE1LF_1RE1RA_1RG0LF_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_0LE1RF_1LE1LA_1LG0RF_0LE0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_355_13 : ~halts (TM_from_str "1RB---_1LC0RF_0RE1RD_0RB1RC_1LF1RC_1LG1RA_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LE1LD_0LB1LC_1RF1LC_1RG1LA_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_355_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0RE0LD_1LC1RF_1RA0RB_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0LE0RD_1RC1LF_1LA0LB_0LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_355_15 : ~halts (TM_from_str "1RB---_1LC1LB_0LD1LA_1RE0LD_0RE0RF_1LG1RF_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_355_16 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RD1RE_0RA1LF_1LG0RF_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LD1LE_0LA1RF_1RG0LF_0RG1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_355_17 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RD1RE_0RG1LF_1LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LD1LE_0LG1RF_1RC0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_355_18 : ~halts (TM_from_str "1RB---_1LC1RA_1RD0LC_0LD0LE_1RF0RA_1RF0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LD0RC_0RD0RE_1LF0LA_1LF0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_355_19 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RF0RG_1LG1RA_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LF0LG_1RG1LA_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_355_20 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1RE0RG_1LF0RD_---0LA_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1LE0LG_1RF0LD_---0RA_1RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_355_21 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0LA_0RF1RE_0RG0RF_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0RA_0LF1LE_0LG0LF_1RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_355_22 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0RD1RE_0RF1LG_0RB0LA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_0LD1LE_0LF1RG_0LB0RA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_355_23 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1LE_1RE1LC_1LA0RG_1LF0LC_0RF0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat C G E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_355_24 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE0RD_0LE1LF_1RC0LG_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_1RE0LD_0RE1RF_1LC0RG_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
