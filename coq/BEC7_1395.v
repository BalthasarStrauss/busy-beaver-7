(* BEC7_1395.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1395) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1395_00 : ~halts (TM_from_str "1RB0RB_1LA1RC_1LD0RC_0LE1LD_0RF0LG_1LA---_0LF0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1395_01 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA0LE_1LG1RF_0LF0RE_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=0001 *)
Lemma bec7_1395_02 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RF1LD_1LE1LG_1LB0LD_1RA0RF_0LB---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1395_03 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD1LD_1RE0LC_0RF1LD_1RG---_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD1RD_1LE0RC_0LF1RD_1LG---_1LE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1395_04 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RF0RD_1LE1RD_0LC0LE_1RA1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LF0LD_1RE1LD_0RC0RE_1LA1LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1395_05 : ~halts (TM_from_str "1RB0RC_0LC0RG_0RD1RC_1LE1RD_0LF0LE_1RA1LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_0LD1LC_1RE1LD_0RF0RE_1LA1RF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1395_06 : ~halts (TM_from_str "1RB0RC_1LA0LG_0RF1LD_1LE0LB_1LC1LA_0LA1RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1395_07 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1RG_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1LG_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1395_08 : ~halts (TM_from_str "1RB0RC_1LA1RF_1LD1RC_0LE0LD_1LA1LE_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LF_1RD1LC_0RE0RD_1RA1RE_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1395_09 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LD0RF_0LD1LE_1RE1RA_0RC1LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LG_1RD0LF_0RD1RE_1LE1LA_0LC1RB_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1395_10 : ~halts (TM_from_str "1RB0RC_1RC1LA_0LD0RA_0LF1LE_---1LC_1LG0LF_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1395_11 : ~halts (TM_from_str "1RB0RC_1RC1RB_1LD0RB_1RF0LE_0LD1LE_1RA0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LA0LG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1395_12 : ~halts (TM_from_str "1RB0RD_1RC---_0RD0RE_1LB1RG_1LF0RE_0LF0LA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_0LD0LE_1RB1LG_1RF0LE_0RF0RA_1RF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1395_13 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD---_1RE1RD_1LF0RE_0LF0LG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD---_1LE1LD_1RF0LE_0RF0RG_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1395_14 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LA1RC_1LE1RD_1LA0LE_0RC1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_0RA1LC_1RE1LD_1RA0RE_0LC1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1395_15 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RE0RF_1RA0RA_0LB1LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1395_16 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LA1LC_1RB0RD_1LF1LE_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1395_17 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_0LA0RG_1LF1RE_0LA0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_0RA0LG_1RF1LE_0RA0RF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1395_18 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LE1LD_0LB1RG_1RF1LE_1RB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1395_19 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LC0LD_0RE1LF_1RA0RC_1LG---_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_0RC0RD_0LE1RF_1LA0LC_1RG---_1RD1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1395_20 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD1LC_1RA0LA_1LF0LE_1LG---_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1395_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RD0RF_0RG1RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LD0LF_0LG1LE_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1395_22 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE1LB_1RG0RF_1LG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE1RB_1LG0LF_1RG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1395_23 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0RA_1LF0RE_0RD1LG_0LF0LG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0RD0LA_1RF0LE_0LD1RG_0RF0RG_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1395_24 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1RC_1LE1RF_1RA1LF_0RD0LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD1LC_1RE1LF_1LA1RF_0LD0RG_1RF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
