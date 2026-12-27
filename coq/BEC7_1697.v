(* BEC7_1697.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1697) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1697_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LE1RD_1RC1LG_0LF0LE_1RF0RD_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RE1LD_1LC1RG_0RF0RE_1LF0LD_0LB1RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1697_01 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RD_1RE0RC_1LF0RG_0LB1LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LD_1LE0LC_1RF0LG_0RB1RB_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1697_02 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RB_0LE1LG_1RA1LF_0LC1LC_0RG0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1697_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LC1RD_0RA1RE_0LF0LD_1LG1LF_0LD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1697_04 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0RG_1LE1RD_0LF0LE_0RA1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1LD0LG_1RE1LD_0RF0RE_0LA1RE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1697_05 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RA_1LE0LC_1RF1LC_1RG1LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1697_06 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_1LE1RD_0LF0LE_0RA1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RF_1RE1LD_0RF0RE_0LA1RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1697_07 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RC_0LE0LD_0RG0LF_1RA1LE_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD1LC_0RE0RD_0LG0RF_1LA1RE_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1697_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RB_0LD0LE_1RF1RC_1RE1LG_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LB_0RD0RE_1LF1LC_1LE1RG_1RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1697_09 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0RA_1RE1RB_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1LD0LA_1LE1LB_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=10 d1=11 *)
Lemma bec7_1697_10 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RB_1LE0LF_0RG1LA_1LG0LG_1RB1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat F C C [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1697_11 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RF_1LE1RC_1LF0LE_0RG0LE_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LF_1RE1LC_1RF0RE_0LG0RE_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_1697_12 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LB_1LE0LC_0LF1LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G A [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1697_13 : ~halts (TM_from_str "1RB---_1LC0LC_0RD1RC_1LE0RE_1LF0LE_0RG0LF_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LD1LC_1RE0LE_1RF0RE_0LG0RF_1RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_1697_14 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB0LG_1RF0LE_0RF0RA_0RG1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1697_15 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1RC_1LE0LD_0RF1RC_1RB1RE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1LC_1RE0RD_0LF1LC_1LB1LE_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1697_16 : ~halts (TM_from_str "1RB---_1LC0RA_1RG0RD_1LE1RD_0LF0LE_0RB0LC_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LG0LD_1RE1LD_0RF0RE_0LB0RC_1LF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1697_17 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RD0LE_1RF1LE_1RG0RG_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LD0RE_1LF1RE_1LG0LG_1LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1697_18 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0RD_1RC0RD_0RG0LF_0LE1RA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE0LD_1LC0LD_0LG0RF_0RE1LA_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1697_19 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0LE0LD_0RF0RB_1RE1RA_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0RE0RD_0LF0LB_1LE1LA_1RC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1697_20 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1LG_1LG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1697_21 : ~halts (TM_from_str "1RB---_1LC1RA_1LD0LC_0RE0LD_1RG0LF_1RF0RB_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD0RC_0LE0RD_1LG0RF_1LF0LB_0LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1697_22 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RF0RF_1RG1RF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LF0LF_1LG1LF_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1697_23 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1RE0RG_0RB1LF_0LB1LA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1LE0LG_0LB1RF_0RB1RA_1RF1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1697_24 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0LC_1RF1LF_1RG0RD_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0RC_1LF1RF_1LG0LD_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
