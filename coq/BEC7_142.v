(* BEC7_142.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 142) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_142_00 : ~halts (TM_from_str "1RB0LC_1RC0LG_1RD1RA_0LE---_1RF1RE_1LB0RE_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RG_1LD1LA_0RE---_1LF1LE_1RB0LE_0RB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_142_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RG_1RE1LE_0LE1LA_0RB1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD0LG_1LE1RE_0RE1RA_0LB1LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_142_02 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0LA_1RE---_1RG1LF_1LE0LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_142_03 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1LG0LE_0LF1LD_1RD---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_142_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LF0LD_1LA0RD_0RB1RB_1LG---_1RD0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_142_05 : ~halts (TM_from_str "1RB0LD_0LC1RF_---0RD_0LE1LG_1LA1LE_1LA0RF_1RE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_142_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RG_1LE0RA_1LA0LE_1RD1RA_0RA---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_142_07 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RG1RA_1LA1LE_1LA1LF_0LA---_1RD0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_142_08 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD1RC_0RB0LD_0LA0RF_1RB0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1RD1LC_0LB0RD_0RA0LF_1LB0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_142_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD1RA_1LE0RD_0LE0LF_1LG1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD1LA_1RE0LD_0RE0RF_1RG1RB_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_142_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD0RC_1RF1LE_1LD0LA_1RG0RB_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_142_11 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RC_0RA1RE_1LF1LG_---0LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_142_12 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD---_1LE0RD_0LB1LE_0LA1LG_1LE0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_142_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LD1LF_1LA1LE_---0LC_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_142_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_0LG1RE_0LE1LC_1RC1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LB_0RG1LE_0RE1RC_1LC1LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_142_15 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1LD_0LE---_1LF0LE_1RG1LC_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_142_16 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1RD0LF_0LG1LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_142_17 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RD1LC_0LC1RA_1LA1LF_---0RA_0RB1RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_142_18 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_0LG1LF_1RC0LB_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_142_19 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1RE1RD_1LF0RD_0RC0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1LE1LD_1RF0LD_0LC0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_142_20 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RA_1LB1RD_0RF1RE_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD1LA_1RB1LD_0LF1LE_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_142_21 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0RA_1RE1RD_1LB0RD_0LB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0LA_1LE1LD_1RB0LD_0RB1RG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_142_22 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0LG_1LA0LF_1RC1LE_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_142_23 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RG_0RA---_1LF0RD_0LG0LF_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1LG_0LA---_1RF0LD_0RG0RF_0LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_142_24 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_1RC1RG_0LA1LE_1RC1RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LF_1LC1LG_0RA1RE_1LC1LF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
