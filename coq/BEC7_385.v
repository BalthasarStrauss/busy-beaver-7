(* BEC7_385.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 385) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_385_00 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RB_1RA0LE_0LD1LC_0LA0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0LB_1LA0RE_0RD1RC_0RA0LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_385_01 : ~halts (TM_from_str "1RB1RA_1RC1LA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_385_02 : ~halts (TM_from_str "1RB1RB_0RC---_1RD0RA_1RE0LB_1LF0RD_0RC0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC---_1LD0LA_1LE0RB_1RF0LD_0LC0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_385_03 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RE1LA_---0LB_1RF1LE_0LG0RF_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_385_04 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1RA_0LE---_0LB1LF_1LB0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RE_1LD1LA_0RE---_0RB1RF_1RB0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=011 *)
Lemma bec7_385_05 : ~halts (TM_from_str "1RB1RB_1RC0RA_0RD1RG_1LE0RF_1LF0LE_0LB0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_0LD1LG_1RE0LF_1RF0RE_0RB0RE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_385_06 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0RA_1LE1RD_1LF0LE_0RG0RE_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD0LA_1RE1LD_1RF0RE_0LG0LE_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=0011 *)
Lemma bec7_385_07 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_0RA1LE_1LD0LE_1RG0RF_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LF_0LA1RE_1RD0RE_1LG0LF_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E D [0] [1] [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_385_08 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LG_1LE1RA_1RF1RE_1LC0RE_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RG_1RE1LA_1LF1LE_1RC0LE_0RC1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_385_09 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RC_1LE0RC_1RG0LF_0LE1LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1LD1LC_1RE0LC_1LG0RF_0RE1RF_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_385_10 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF0RB_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF0LB_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_385_11 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD1RA_1LE0RE_1LF0LF_1LB0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_0LD1LA_1RE0LE_1RF0RF_1RB0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_385_12 : ~halts (TM_from_str "1RB1RC_1LA1RC_1RD1LC_---0RE_0RF1RE_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LC_1LD1RC_---0LE_0LF1LE_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_385_13 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF---_1LD1RG_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF---_1RD1LG_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_385_14 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_385_15 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_385_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RD1LC_0LE0RD_0RB1LE_1LG0LC_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_385_17 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RB1LD_0LB0LG_1RF1LE_0RA0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_385_18 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RE0LD_0LC1LB_1RF1RA_1LD---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LE0RD_0RC1RB_1LF1LA_1RD---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_385_19 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_385_20 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0LA---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0RA---_1RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_385_21 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RG_0RE0RG_0RF1RE_1LG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LG_0LE0LG_0LF1LE_1RG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_385_22 : ~halts (TM_from_str "1RB1RD_0LC---_1RD1LC_1RF0LE_0LD1LD_0RF1RG_1RA1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_385_23 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RC_1RE1RF_---1LA_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LC_1LE1LF_---1RA_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_385_24 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RA1LC_---0RE_1LF1RE_1LE0RG_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_1LA1RC_---0LE_1RF1LE_1RE0LG_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
