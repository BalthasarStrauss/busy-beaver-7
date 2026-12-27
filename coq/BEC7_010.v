(* BEC7_010.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 10) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_010_00 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1RE1LF_1LF---_1LG1RG_1RB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_010_01 : ~halts (TM_from_str "1RB0RE_0LC---_1LF1RD_1LE0RA_1LC1RA_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RF1LD_1RE0LA_1RC1LA_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_010_02 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RG0RF_1LC1RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_1RC1LE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=10 *)
Lemma bec7_010_03 : ~halts (TM_from_str "1RB0RE_0RC1RA_0LD---_1LE0LE_0RF0LD_1LD1RG_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LA_0RD---_1RE0RE_0LF0RD_1RD1LG_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_010_04 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_1LC0LF_1RC0RA_0RG0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_010_05 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RG0RF_1LG1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LG0LF_1RG1LE_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_010_06 : ~halts (TM_from_str "1RB0RF_0LC0LA_1LE1LD_0LC0LD_1RF---_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_010_07 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE0RF_1LD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE0LF_1RD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_010_08 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1RC_1LE0LD_0RF0LG_1RA1RE_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RD1LC_1RE0RD_0LF0RG_1LA1LE_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_010_09 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RE0LD_1LB---_0LB1LF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G A [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_010_10 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE0LG_0RA1RE_1RA---_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE0RG_0LA1LE_1LA---_1RD1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_010_11 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD1RC_1LE0LD_0RF0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LF_1RD1LC_1RE0RD_0LF0RD_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_010_12 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1RF_0RA1LE_0LD0LE_0RA0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1LF_0LA1RE_0RD0RE_0LA0LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_010_13 : ~halts (TM_from_str "1RB0RG_0LC---_1LE1LD_1LE1LF_1RF0LC_1LC0RG_0RA1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_010_14 : ~halts (TM_from_str "1RB0RG_0LC1LC_1LD1RC_1LE0LD_0RE1RF_0RA1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RC_1RD1LC_1RE0RD_0LE1LF_0LA1RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_010_15 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD1RD_1LE0LF_1RB0LE_1RA1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD1LD_1RE0RF_1LB0RE_1LA1LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_010_16 : ~halts (TM_from_str "1RB0RG_1LC---_1LE1RD_1RC0RC_1LF0LE_1RA1LE_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RE1LD_1LC0LC_1RF0RE_1LA1RE_0LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=11 *)
Lemma bec7_010_17 : ~halts (TM_from_str "1RB0RG_1LC0LB_0RD1LD_0LE0RF_0RA0LD_1RE---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_0LD1RD_0RE0LF_0LA0RD_1LE---_1RC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_010_18 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA---_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1111 *)
Lemma bec7_010_19 : ~halts (TM_from_str "1RB0RG_1LC1LC_0LE0LD_1LB0RD_0LF---_0LG1RB_1RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [1;1;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_010_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB0LE_1RF0RE_1RA---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB0RE_1LF0LE_1LA---_1LE0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_010_21 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LD_0RF1RF_0RA0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RD_0LF1LF_0LA0RA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_010_22 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_---0RF_0RG0RG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_---0LF_0LG0LG_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_010_23 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA1RG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA1LG_1LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_010_24 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0RF0RA_1LC0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0LF0LA_1RC0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
