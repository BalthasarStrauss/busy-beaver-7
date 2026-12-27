(* BEC7_532.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 532) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_532_00 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE1RC_1LD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE1LC_1RD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_532_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB0LD_0LE1LB_1RC0LD_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB0RD_0RE1RB_1LC0RD_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_532_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_1LA0RD_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_1RA0LD_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_532_03 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LC1LD_1RD1RE_0RA1LA_---1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0RC1RD_1LD1LE_0LA1RA_---1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_532_04 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RD0LC_1LE---_1LF0LG_0RB0RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0LD0RC_1RE---_1RF0RG_0LB0LG_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C F [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_532_05 : ~halts (TM_from_str "1RB1RG_0LB0LC_1RD1RF_0RE1RA_1LC1RE_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB0RC_1LD1LF_0LE1LA_1RC1LE_1RB0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_532_06 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RE0RD_1LB1RD_0RF1RA_1LC1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_1LE0LD_1RB1LD_0LF1LA_1RC1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_532_07 : ~halts (TM_from_str "1RB1RG_0LC0RE_0RF1LD_1RB0LD_1LF---_0RA---_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LE_0LF1RD_1LB0RD_1RF---_0LA---_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_532_08 : ~halts (TM_from_str "1RB1RG_0LC1RA_---1RD_1LE0RD_0LE1LF_1RA1LB_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LA_---1LD_1RE0LD_0RE1RF_1LA1RB_0LA1RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_532_09 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_0RE0LD_1LC1RF_0RG0LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LC_0LE0RD_1RC1LF_0LG0RE_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_532_10 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0RE_1LB1RD_1RF1LE_---0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0LE_1RB1LD_1LF1RE_---0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_532_11 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD1LA_1LE---_1LF1LB_1RG1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_532_12 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1RB_0LE---_1LF0LD_1LG1LD_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD1LB_0RE---_1RF0RD_1RG1RD_1RA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_532_13 : ~halts (TM_from_str "1RB1RG_0RC0RD_0RD0LE_1RE0RA_1LF1RD_1LC0LF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LD_0LD0RE_1LE0LA_1RF1LD_1RC0RF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_532_14 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0RF_1LE1RD_0RC0LE_---1LA_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD0LF_1RE1LD_0LC0RE_---1RA_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_532_15 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RD_1LE1RF_1RB0LE_1LB0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD1LD_1RE1LF_1LB0RE_1RB0LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_532_16 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RF_1LE0RF_1RB0LE_0RE1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD1LF_1RE0LF_1LB0RE_0LE1LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_532_17 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0RE0LD_1LF1RF_1LD0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0LE0RD_1RF1LF_1RD0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_532_18 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RF1RD_1LE0RD_0LE0LB_1RD0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LF1LD_1RE0LD_0RE0RB_1LD0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_532_19 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_532_20 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1LC_1RF---_0LD0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1RC_1LF---_0RD0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_532_21 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_1RE1LD_1LF0RF_0RA1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_1LE1RD_1RF0LF_0LA1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_532_22 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_0RE0RG_1RA1RF_0RE0RD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_0LE0LG_1LA1LF_0LE0LD_---0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_532_23 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_0RE0LD_1LC1RF_1LD0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_0LE0RD_1RC1LF_1RD0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_532_24 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RF_1LE1RD_0RC0LE_---0RG_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LF_1RE1LD_0LC0RE_---0LG_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.
