(* BEC7_1528.v — 18 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1528) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1528_00 : ~halts (TM_from_str "1RB1RF_1RC1RD_0RD0LG_1RE1RA_1LA0RB_---1LC_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_0LD0RG_1LE1LA_1RA0LB_---1RC_0RC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B G G (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1528_01 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD0RB_1RA0LE_0LG1LC_1RC1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD0LB_1LA0RE_0RG1RC_1LC1LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1528_02 : ~halts (TM_from_str "1RB1RG_0LC---_1RF1RD_1LE0RD_0LE1LC_0RG1RF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LF1LD_1RE0LD_0RE1RC_0LG1LF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1528_03 : ~halts (TM_from_str "1RB1RG_0LC0RG_---1LD_1LE0LD_0RF1LC_0RE1RA_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LG_---1RD_1RE0RD_0LF1RC_0LE1LA_1LA0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_1528_04 : ~halts (TM_from_str "1RB1RG_0RC---_0LD1RD_0RE0LC_1LF0RA_1LD1LA_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_0RD1LD_0LE0RC_1RF0LA_1RD1RA_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G C D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1528_05 : ~halts (TM_from_str "1RB1RG_0RC0RG_0RD---_0LD0LE_1RA1RF_1LD0RF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_0LD---_0RD0RE_1LA1LF_1RD0LF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1528_06 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD---_1LE0RD_0LE0LF_1LG0RC_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD---_1RE0LD_0RE0RF_1RG0LC_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1528_07 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RC_0LE0LD_1RF1LE_0LE1RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD1LC_0RE0RD_1LF1RE_0RE1LA_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1528_08 : ~halts (TM_from_str "1RB1RG_0RC1RB_1RD---_1LE1RD_0LF0LE_1RA1LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1LD---_1RE1LD_0RF0RE_1LA1RF_0RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1528_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RB0LD_0LE1LB_1RF0LD_1RB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LB0RD_0RE1RB_1LF0RD_1LB1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1528_10 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0LE0RA_1RE0RF_1LD1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0RE0LA_1LE0LF_1RD1LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1528_11 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1LD_1RF1LF_0LD0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1RD_1LF1RF_0RD0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1528_12 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_1RE0RB_0LD1RF_0RG1LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_1LE0LB_0RD1LF_0LG1RA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1528_13 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1RC_0RB0LD_---0LF_0RG1RF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD1LC_0LB0RD_---0RF_0LG1LF_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1528_14 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1RC_0RB0LD_---0RF_0LD0RA_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD1LC_0LB0RD_---0LF_0RD0LA_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1528_15 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE1LD_1LC0LD_0RF---_1RA0RF_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_0RE1RD_1RC0RD_0LF---_1LA0LF_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D C [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1528_16 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_0RE0LD_1LC1RF_1LG0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_0LE0RD_1RC1LF_1RG0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1528_17 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_1LE0LE_0LA1LC_1RC1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_1RE0RE_0RA1RC_1LC1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
