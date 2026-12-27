(* BEC7_1127.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1127) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1127_00 : ~halts (TM_from_str "1RB1RA_1LC0LF_1LE0LD_0LC1LB_0RA---_0RG1RE_1RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_1RE0RD_0RC1RB_0LA---_0LG1LE_1LG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1127_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC0LC_1LB0RF_1RG1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC0RC_1RB0LF_1LG1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1127_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LD1LD_1LE0LG_1RF0LC_---1RB_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RD1RD_1RE0RG_1LF0RC_---1LB_0LE0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1127_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1RD1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1LD1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1127_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF1RG_1LA0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF1LG_1RA0LB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1127_05 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LA1RF_0RG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RA1LF_0LG0LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1127_06 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LD1RF_1RG0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RD1LF_1LG0LA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1127_07 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LF0RF_1RG1RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RF0LF_1LG1LA_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1127_08 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG0RF_0RG---_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG0LF_0LG---_0RC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=00 d1=11 *)
Lemma bec7_1127_09 : ~halts (TM_from_str "1RB1RA_1LC1RG_0RF1LD_0LE0LD_1LC1RC_0RG0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LG_0LF1RD_0RE0RD_1RC1LC_0LG0LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D C [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1127_10 : ~halts (TM_from_str "1RB1RA_1RC0RA_0LD1RG_1LE1RE_1RD0LF_0RB0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_0RD1LG_1RE1LE_1LD0RF_0LB0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1127_11 : ~halts (TM_from_str "1RB1RA_1RC1LA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1127_12 : ~halts (TM_from_str "1RB1RB_0RC0RB_0LD0RD_0LE---_0RG0LF_1LG1LF_1RA0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1127_13 : ~halts (TM_from_str "1RB1RB_0RC0RB_1RD0RA_1LE---_1LF1RE_0LG0LF_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LB_1LD0LA_1RE---_1RF1LE_0RG0RF_0LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1127_14 : ~halts (TM_from_str "1RB1RB_0RC1RA_1LD1RD_1LE1RF_1RB0LE_0LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LA_1RD1LD_1RE1LF_1LB0RE_0RB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1127_15 : ~halts (TM_from_str "1RB1RB_1LC0RD_1LD0LC_1RE0RF_1RA1RF_0RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LD_1RD0RC_1LE0LF_1LA1LF_0LD0RG_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [0;1;0;0] [0;0;1;0] [1;0;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1127_16 : ~halts (TM_from_str "1RB1RC_0LA1RG_1LD---_0LF1LE_1LD0LC_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1127_17 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_1LE0RG_1LF1RE_0RD0LF_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_1RE0LG_1RF1LE_0LD0RF_0RD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1127_18 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1127_19 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LC_1RE0RG_0RF1RG_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RC_1LE0LG_0LF1LG_1RB0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1127_20 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RF_0RE1RG_0LC1RE_1LB0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LF_0LE1LG_0RC1LE_1RB0LF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1127_21 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RA_1LE1RG_1LF1RE_0RD0LF_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1LD0LA_1RE1LG_1RF1LE_0LD0RF_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1127_22 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD0LC_1RE1LC_1RF0RE_0LB0LA_1LA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1127_23 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LD0LC_0RA1LB_1RF0LF_1RB0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LE_1RD0RC_0LA1RB_1LF0RF_1LB0LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1127_24 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RG_---1LE_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
