(* BEC7_859.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 859) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_859_00 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RB_1LE---_0RG0LF_0LE1LD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LB_1RE---_0LG0RF_0RE1RD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_859_01 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA---_1LE0RD_0LE1LA_1RG0LA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA---_1RE0LD_0RE1RA_1LG0RA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_859_02 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LF0LF_1LG1LD_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_859_03 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1RF0LF_---1LD_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_859_04 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LF_1LG0LD_1LE0LF_1RB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_859_05 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RF_1LE0RD_0LE1LC_1LA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RB_0RA0LF_1RE0LD_0RE1RC_1RA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_859_06 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LA0RC_1LE---_1LB0LF_1LD1LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_859_07 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RB_0LD0LE_1RF1RB_0LA0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LB_0RD0RE_1LF1LB_0RA0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_859_08 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD1RG_1RA1RE_1LF0RE_0LF0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD1LG_1LA1LE_1RF0LE_0RF0RD_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_859_09 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD1RA_1LA0LD_1LD1RE_0RG1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LF_1RD1LA_1RA0RD_1RD1LE_0LG1RA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_859_10 : ~halts (TM_from_str "1RB1RE_1LC---_0LE1LD_1LE0RG_0RF0LC_1RG0RA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_0RE1RD_1RE0LG_0LF0RC_1LG0LA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_859_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1RC_1LE0LD_0RF0LD_0LA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1LC_1RE0RD_0LF0RD_0RA1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_859_12 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC0LD_1RA1LD_0RA0RF_---1RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC0RD_1LA1RD_0LA0LF_---1LG_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_859_13 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC0LD_1RA1LD_1RF0RG_0LE---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC0RD_1LA1RD_1LF0LG_0RE---_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_859_14 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RA0LD_0RB1LE_0LC1LF_---0LG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_859_15 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD0LC_1LA0RG_1RF0RG_0RB0RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD0RC_1RA0LG_1LF0LG_0LB0LE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_859_16 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD1RC_1LE0RC_1RB0LF_0LG1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_1LD1LC_1RE0LC_1LB0RF_0RG1RD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_859_17 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RF_0RD1RF_0LG0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LF_0LD1LF_0RG0RB_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_859_18 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RG_1LA---_1LF0RE_0LF0LA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LG_1RA---_1RF0LE_0RF0RA_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_859_19 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD1RG_---1RA_1LF1RF_1RE0LG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LD_1RD1LG_---1LA_1RF1LF_1LE0RG_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_859_20 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1RC_1LE0LD_0RA0RG_0LA---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1LC_1RE0RD_0LA0LG_0RA---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_859_21 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RC_0LD0LE_0RA0LF_1RA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD0LC_0RD0RE_0LA0RF_1LA1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_859_22 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD0RB_1LA---_1LF0RE_0LF0LA_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD0LB_1RA---_1RF0LE_0RF0RA_1RA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_859_23 : ~halts (TM_from_str "1RB1RF_0LC0LC_0LB1LD_1LE0RG_1RA0LC_---1RE_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RC_0RB1RD_1RE0LG_1LA0RC_---1LE_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_859_24 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RG_---0RF_1RC0RA_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LG_---0LF_1LC0LA_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
