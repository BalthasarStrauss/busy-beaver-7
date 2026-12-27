(* BEC7_1719.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1719) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1719_00 : ~halts (TM_from_str "1RB0RD_1RC0RE_1RD1RF_0LE0LA_0RG1LF_1RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_1LD1LF_0RE0RA_0LG1RF_1LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1719_01 : ~halts (TM_from_str "1RB0RD_1RC1LG_0LA0RC_0LE---_1LF0LA_0RB1LD_1LB1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1719_02 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RG0RF_---1RE_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_---1LE_1RB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1719_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE0LD_0LC0LA_0RF---_1RA0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LE0RD_0RC0RA_0LF---_1LA0LG_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1719_04 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1RD_1RB0RF_1LA1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1LD_1LB0LF_1RA1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1719_05 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RE1RG_1LB0RF_1RD---_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LE1LG_1RB0LF_1LD---_1RA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1719_06 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1RE1LC_0LF0RA_---0LG_1LD1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1719_07 : ~halts (TM_from_str "1RB0RE_1RC0LC_1RD1LG_0LA0RD_0LE1LF_---0LG_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1719_08 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD1RG_1LE1RA_1LF1RD_0RD0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RF_0LD1LG_1RE1LA_1RF1LD_0LD0RB_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1719_09 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD---_1LE1LD_0LF1LC_1LA0LC_0RB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1719_10 : ~halts (TM_from_str "1RB0RE_1RC1RD_1RD0RB_1RE1RD_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_1LD0LB_1LE1LD_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1719_11 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LC0LD_1RA1LD_1RF1RE_1LC0RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_0RC0RD_1LA1RD_1LF1LE_1RC0LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1719_12 : ~halts (TM_from_str "1RB0RF_0LC---_0RD1LC_1RE0LB_1RF1RG_1RA0RC_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0LD1RC_1LE0RB_1LF1LG_1LA0LC_0LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1719_13 : ~halts (TM_from_str "1RB0RF_0LC1LE_1RE1LD_1LC0LG_---1RF_0LB0RA_0LD1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1719_14 : ~halts (TM_from_str "1RB0RF_0LC1LG_---1LD_1LE1RB_1RA0LD_0RA1RE_1LC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1719_15 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RD1LA_1LF1RE_1RD---_1LB1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0LD1RA_1RF1LE_1LD---_1RB1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1719_16 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0LC1LB_0LF0RE_0LC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_0RC1RB_0RF0LE_0RC1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1719_17 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1RC_0RB0LD_0LA1LF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1LC_0LB0RD_0RA1RF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1719_18 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_0RA0RF_0RG---_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_0LA0LF_0LG---_1RA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1719_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1LE_1RA0RE_---1RG_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LE_---1LG_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1719_20 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA0LE_1RG---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA0RE_1LG---_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1719_21 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0RF0LE_1RG0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0LF0RE_1LG0RG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1719_22 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_1RF0RA_1RG1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_1LF0LA_1LG1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1719_23 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LE0LD_1LC---_1LF0LF_1LA0LE_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G A [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1719_24 : ~halts (TM_from_str "1RB0RF_1RC---_0LC0LD_1RD1RE_1LC0RF_0RE1RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0RC0RD_1LD1LE_1RC0LF_0LE1LG_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
