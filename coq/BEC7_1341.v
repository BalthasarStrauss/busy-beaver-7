(* BEC7_1341.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1341) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1341_00 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE1LB_1RB0LE_0RG---_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE1RB_1LB0RE_0LG---_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1341_01 : ~halts (TM_from_str "1RB0RF_0RC1RC_0RD1RC_1LE---_1LA---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LC_0LD1LC_1RE---_1RA---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1341_02 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1RC_1RE0LD_0LA1RA_0RG0RC_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RD1LC_1LE0RD_0RA1LA_0LG0LC_0RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1341_03 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LE1LD_1LC0LD_0LF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1341_04 : ~halts (TM_from_str "1RB0RF_1LC0LB_---0LD_1RE0RG_1RA1RF_1LD1RF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_---0RD_1LE0LG_1LA1LF_1RD1LF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1341_05 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LE1LD_0LB---_1RF1LE_0RG0RF_0LA1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1341_06 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD0LB_1RE0LD_0RE0RA_1RA---_0LC1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1341_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1RC_0LE0LD_0RF0LC_0RG---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1LC_0RE0RD_0LF0RC_0LG---_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=001 *)
Lemma bec7_1341_08 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LD1LC_1LE1RB_1RA0LC_---0RG_0RA1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat C G A [0] [0] [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1341_09 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_1RF---_1LG0RC_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_0RB1LE_1LF---_1RG0LC_0LF0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1341_10 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_0LF0RA_1RA0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_0RF0LA_1LA0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1341_11 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0RA0LD_1RG1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0LA0RD_1LG1LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1341_12 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_1LG0RA_1LE1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_1RG0LA_1RE1LA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1341_13 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1LB_1RG0RF_1LE0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1RB_1LG0LF_1RE0RD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1341_14 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1RG_0RA1RE_1RA---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1LG_0LA1LE_1LA---_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1341_15 : ~halts (TM_from_str "1RB0RF_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1341_16 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD0RE_1LC1LA_---0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1LD0LE_1RC1RA_---0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1341_17 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RB_0RA0LE_0LD1LC_0RG1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0LB_0LA0RE_0RD1RC_0LG1LD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1341_18 : ~halts (TM_from_str "1RB0RG_0LC1RC_1LD1RC_1LE0LD_0RE1RF_0RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LC_1RD1LC_1RE0RD_0LE1LF_0LA0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1341_19 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RC_1LE0LD_1RA0RF_1RC1LD_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LC_1RE0RD_1LA0LF_1LC1RD_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_1341_20 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1RB_0LE1RB_0RA1LF_0LB0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD1LB_0RE1LB_0LA1RF_0RB0LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1341_21 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD1LC_1RA0LC_1LD0RF_1RE1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_0RD1RC_1LA0RC_1RD0LF_1LE1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1341_22 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RG1LD_0RB0LG_1RD0RF_1RD---_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_0LG1RD_0LB0RG_1LD0LF_1LD---_0RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1341_23 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RG1LD_0RB0LG_1RD1RF_0LB---_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_0LG1RD_0LB0RG_1LD1LF_0RB---_0RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1341_24 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_0LC1LC_1RF1RG_0RA1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1LE0RD_0RC1RC_1LF1LG_0LA1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.
