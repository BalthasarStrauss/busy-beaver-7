(* BEC7_530.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 530) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_530_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD1LC_1LE0RD_1RB0LG_0LD0RD_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_530_01 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LC1RE_1LB1RF_1RD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RC1LE_1RB1LF_1LD0LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_530_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RC_1RC1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_530_03 : ~halts (TM_from_str "1RB1RA_0LC---_1RD1LC_1RE0RD_0LF0LA_0LG1LE_0RA0LA") c0.
Proof. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_530_04 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1LE_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_530_05 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_1RF1LE_0RG0RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_1LF1RE_0LG0LG_1RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_530_06 : ~halts (TM_from_str "1RB1RA_0RC1RF_1RD---_1LE1RD_0LF0LE_1LG0RB_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LF_1LD---_1RE1LD_0RF0RE_1RG0LB_1LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_530_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_0RB1RF_0LC0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_0LB1LF_0RC0LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_530_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_0RF1RG_0LA---_1LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_0LF1LG_0RA---_1RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_530_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1LF_1RG1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1RF_1LG1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_530_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_0LF1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_0RF1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_530_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF1RG_1LD0RB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF1LG_1RD0LB_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_530_12 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0LA1RF_0RA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0RA1LF_0LA0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_530_13 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0LD0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0RD0LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_530_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RG1RF_1LG0RC_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LG1LF_1RG0LC_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_530_15 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LG_0RA1RF_1RA0RC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RG_0LA1LF_1LA0LC_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_530_16 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LG1LD_1RB0LD_1RE1RF_---0RG_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1RG1RD_1LB0RD_1LE1LF_---0LG_0LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_530_17 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RE1LD_0LB0LD_---0LF_0RF0RG_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_1LE1RD_0RB0RD_---0RF_0LF0LG_0LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_530_18 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0RC_0LD0LE_1RE0LF_1RG1LF_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_1RD0LC_0RD0RE_1LE0RF_1LG1RF_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_530_19 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD1RC_1LE0RC_1RA0LF_0LE1LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_530_20 : ~halts (TM_from_str "1RB1RA_1RC1LC_1LD1RG_1RF0LE_0LD1LD_0RF0RA_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_530_21 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0RB_1RA0LE_0LG1LC_1RC1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD0LB_1LA0RE_0RG1RC_1LC1LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_530_22 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD---_0LE0RE_1LF0RA_0LG1LE_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_530_23 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0RC_0LD1LA_0RF1RB_1RG1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LE_1RD0LC_0RD1RA_0LF1LB_1LG1LB_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_530_24 : ~halts (TM_from_str "1RB1RC_0RC---_0LC1RD_0RE1RA_1LF0RD_0LF0LG_1RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_0RC1LD_0LE1LA_1RF0LD_0RF0RG_1LG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
