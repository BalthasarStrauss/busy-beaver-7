(* BEC7_474.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 474) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_474_00 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD1RC_1LE0RD_1RB0LE_1RG---_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD1LC_1RE0LD_1LB0RE_1LG---_1RD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_474_01 : ~halts (TM_from_str "1RB0RF_1LC---_0LC0LD_1RD1RE_1LC0RF_0RE1RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RC0RD_1LD1LE_1RC0LF_0LE1LG_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_474_02 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1RB_1RA1RG_1LD1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1LB_1LA1LG_1RD1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_474_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_1LE0LD_1LB0RC_1RG0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_1RE0RD_1RB0LC_1LG0LC_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_474_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RE0LD_1RA0LC_1RD1RF_0RG---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LE0RD_1LA0RC_1LD1LF_0LG---_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_474_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0LF_1LF0LB_0RB0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0RF_1RF0RB_0LB0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_474_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_1LA0LD_0RA1RB_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_1RA0RD_0LA1LB_0LG0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_474_07 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RE_0LD1RE_1LA1RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LE_0RD1LE_1RA1LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_474_08 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LG_1LE0LD_1RA0LF_0RC1LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RG_1RE0RD_1LA0RF_0LC1RA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_474_09 : ~halts (TM_from_str "1RB0RG_0RC0RB_1RD1LF_1LE1RD_0LF0LE_0RA1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LB_1LD1RF_1RE1LD_0RF0RE_0LA1RE_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_474_10 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD---_0RE1LC_1RF0LE_1LD0RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RF_0RD---_0LE1RC_1LF0RE_1RD0LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_474_11 : ~halts (TM_from_str "1RB0RG_0RC1LF_0RD0RA_1RE1RD_1LB1RA_0LE0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RF_0LD0LA_1LE1LD_1RB1LA_0RE0RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_474_12 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RF_1LE1RA_1RB0LE_---1LG_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0LF_1RE1LA_1LB0RE_---1RG_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_474_13 : ~halts (TM_from_str "1RB0RG_1LC---_0RD1RC_1LE0RA_1LF1RG_0LB0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LD1LC_1RE0LA_1RF1LG_0RB0RF_0RA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_474_14 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RD0LC_1LB1RE_1RA1RF_0RA1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RD_0LD0RC_1RB1LE_1LA1LF_0LA1RD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_474_15 : ~halts (TM_from_str "1RB0RG_1LC0LD_1LD0LB_1RB1LE_0LF1LD_1RG---_1RA0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_474_16 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LC1LD_1RD1RE_0RF1LB_1RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LB_0RC1RD_1LD1LE_0LF1RB_1LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_474_17 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD1LC_1RA0LC_1LD0RF_1RE1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_0RD1RC_1LA0RC_1RD0LF_1LE1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_474_18 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD1RC_0RB0LD_1RF1LE_0LG0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD1LC_0LB0RD_1LF1RE_0RG0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_474_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_1LE0RF_1LF0LG_1LG---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_1RE0LF_1RF0RG_1RG---_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_474_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LB1RE_1RF---_1LA0RC_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_0RB1LE_1LF---_1RA0LC_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_474_21 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE1RD_0RC1RD_0LF0RB_0RA0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RE1LD_0LC1LD_0RF0LB_0LA0RE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_474_22 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LC_0LE1LE_0RA0RF_0LB1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1LD0RC_0RE1RE_0LA0LF_0RB1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_474_23 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LC_0RE1LD_1LF1RE_---1LA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RA0RC_0LE1RD_1RF1LE_---1RA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_474_24 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0RF0RA_0LA0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0LF0LA_0RA0RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.
