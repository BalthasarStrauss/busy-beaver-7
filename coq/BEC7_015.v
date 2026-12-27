(* BEC7_015.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 15) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_015_00 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA1LG_1LF0RF_---0RD_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA1RG_1RF0LF_---0LD_1LF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_015_01 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD---_0LD1LA_1LD0RE_0RG1LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD---_0RD1RA_1RD0LE_0LG1RG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_015_02 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD0RE_1LB1RD_---1LF_1RG0RA_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD0LE_1RB1LD_---1RF_1LG0LA_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_015_03 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1RE0LF_0LA---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1LE0RF_0RA---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_015_04 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LA1RC_1RE1RD_0LC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RD_1RA1LC_1LE1LD_0RC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_015_05 : ~halts (TM_from_str "1RB1RF_0RC1RA_0LD0RD_1LE0RB_1RB0LE_0RG---_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LA_0RD0LD_1RE0LB_1LB0RE_0LG---_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_015_06 : ~halts (TM_from_str "1RB1RF_0RC1RA_0LD0RD_1LE1LA_1RB0LE_1LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LA_0RD0LD_1RE1RA_1LB0RE_1RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_015_07 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE---_1RB0LE_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE---_1LB0RE_0RC0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_015_08 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0RE0LG_0LC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0LE0RG_0RC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_015_09 : ~halts (TM_from_str "1RB1RF_1LB1LC_1LD---_1RE0LD_0RE0RA_1LG0RF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_015_10 : ~halts (TM_from_str "1RB1RF_1LC---_0RF1LD_0RE1RD_1LC1RA_1LG0RC_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LF1RD_0LE1LD_1RC1LA_1RG0LC_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_015_11 : ~halts (TM_from_str "1RB1RF_1LC---_1RF1RD_1LE0RD_0LE1LC_1LE1RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LF1LD_1RE0LD_0RE1RC_1RE1LG_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_015_12 : ~halts (TM_from_str "1RB1RF_1LC0LD_0LD0LB_1LE1LG_1RA---_0RA0RF_0LD1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_015_13 : ~halts (TM_from_str "1RB1RF_1LC0LE_0RA0LD_1RE1LG_0LB0RE_1RA---_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_015_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0LC1LB_1RE1LB_0RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE0RD_0RC1RB_1LE1RB_0LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_015_15 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0RB_1RA0LE_0LD1LC_1RG0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0LB_1LA0RE_0RD1RC_1LG0RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_015_16 : ~halts (TM_from_str "1RB1RG_0LC---_0RE1LD_0LC0LD_1LF0RD_0RG1RC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LE1RD_0RC0RD_1RF0LD_0LG1LC_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_015_17 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LA1RC_1RE0LE_1RF---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LD_1RA1LC_1LE0RE_1LF---_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_015_18 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0RA_1RF0LE_0LB---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD1LA_1RE0LA_1LF0RE_0RB---_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_015_19 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LC0LD_0LE0RF_1RD1RE_0LA1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LG_0RC0RD_0RE0LF_1LD1LE_0RA1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_015_20 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_0LE0LD_1RE0RF_1LD1RA_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_0RE0RD_1LE0LF_1RD1LA_1RE1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_015_21 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1LF_0LE0LD_1RE0RB_1RB1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD1RF_0RE0RD_1LE0LB_1LB1LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_015_22 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0LE_0RE0LD_1LF1RA_1LD1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0RE_0LE0RD_1RF1LA_1RD1RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_015_23 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD0RC_1RF1LE_1RC0LE_1LG---_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD0LC_1LF1RE_1LC0RE_1RG---_0LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_015_24 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_1RB0LE_0LD1LC_1RC1LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_1LB0RE_0RD1RC_1LC1RA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
