(* BEC7_138.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 138) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_138_00 : ~halts (TM_from_str "1RB---_0LC0LA_1LC0LD_1RE1LD_1RF0RE_1LG0RF_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_138_01 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RD_0RF1RG_1LC1RF_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LD_0LF1LG_1RC1LF_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_138_02 : ~halts (TM_from_str "1RB---_0LC0LE_0LD1LB_1RA1LC_0RC1LF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_138_03 : ~halts (TM_from_str "1RB---_0LC0LF_1LD1LB_1RE0LD_0RE0RA_0LC0RG_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_138_04 : ~halts (TM_from_str "1RB---_0LC1LB_1RD0LB_0RE1RF_1LC0RG_1RB1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RB_1LD0RB_0LE1LF_1RC0LG_1LB1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_138_05 : ~halts (TM_from_str "1RB---_0LC1LD_0LG1LA_1RE1LD_1RF0RE_0LF1LB_1RE1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_138_06 : ~halts (TM_from_str "1RB---_0LC1RD_0RD0RC_1LE0LG_0LF1LF_1LA1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_138_07 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_1RF1LE_1RF0LE_0RF0RG_1LB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_138_08 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RF_1LB1LF_0LB0LF_0RA1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LF_1RB1RF_0RB0RF_0LA1LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_138_09 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0LE_1LC1LF_1RA0LG_1RB1LF_1RC1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_138_10 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LG_1LE1RA_1RC0LF_1RA1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_138_11 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LG_1RE---_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RG_1LE---_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_138_12 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RC_0LD0LE_1RF1LE_1RA0RG_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LC_0RD0RE_1LF1RE_1LA0LG_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_138_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RB_0LE0RC_1LF0LD_1LA1LD_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LB_0RE0LC_1RF0RD_1RA1RD_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_138_14 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0RG_1LE1RD_0LF0LE_0RA0LD_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1LD0LG_1RE1LD_0RF0RE_0LA0RD_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_138_15 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD0LE_1RF1LD_1RG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD0RE_1LF1RD_1LG---_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_138_16 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0RF_1RE0LD_1LC1LB_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0LF_1LE0RD_1RC1RB_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_138_17 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LE_1RE0RE_0LF0RG_0RC1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RE_1LE0LE_0RF0LG_0LC1RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_138_18 : ~halts (TM_from_str "1RB---_1LB1RC_0RA0RD_1RE0LF_1RF0RD_0LG0RC_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LA0LD_1LE0RF_1LF0LD_0RG0LC_0LD1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_138_19 : ~halts (TM_from_str "1RB---_1LC0LB_0RC1RD_0RF1LE_1LB1RE_0RG0LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LC1LD_0LF1RE_1RB1LE_0LG0RA_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_138_20 : ~halts (TM_from_str "1RB---_1LC0LE_0RD1RC_1LE0RG_1LF1LC_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LD1LC_1RE0LG_1RF1RC_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_138_21 : ~halts (TM_from_str "1RB---_1LC0LG_0LE1LD_1RC0LB_1RF0LE_0RF0RA_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_138_22 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_1LE0LD_0RF0LF_0RG1RF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_1RE0RD_0LF0RF_0LG1LF_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=1 *)
Lemma bec7_138_23 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RF0RF_0RG1RF_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LF0LF_0LG1LF_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_138_24 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_1RF1RB_0RG0RA_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_1LF1LB_0LG0LA_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
