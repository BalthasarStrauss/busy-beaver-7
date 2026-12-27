(* BEC7_417.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 417) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_417_00 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RE_0RE1LD_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LE_0LE1RD_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_417_01 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RE_1LA1RE_---1RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LE_1RA1LE_---1LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_417_02 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RC_0RE0LD_1LC1RA_1LC0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LC_0LE0RD_1RC1LA_1RC0LG_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_417_03 : ~halts (TM_from_str "1RB0RF_1RC1LB_0LD0RC_0RB1LE_0LF0RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_417_04 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD0RE_1LE---_1LA1RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1LD0LE_1RE---_1RA1LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_417_05 : ~halts (TM_from_str "1RB0RG_0LC1RC_1LD1RC_0RE0LD_0LC1RF_0RA---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LC_1RD1LC_0LE0RD_0RC1LF_0LA---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_417_06 : ~halts (TM_from_str "1RB0RG_0LC1RE_1RB1LD_1LC0LF_0RE0RA_1RB0LD_1RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_417_07 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RF_1LE1RG_0RF0LE_1LD1RA_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LF_1RE1LG_0LF0RE_1RD1LA_1LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_417_08 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0RA_1RE1RD_1LB0RD_0LB1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0LA_1LE1LD_1RB0LD_0RB1RE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_417_09 : ~halts (TM_from_str "1RB0RG_0RC0LG_1RD---_1LE1RD_0LF0LE_1RA1LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_1LD---_1RE1LD_0RF0RE_1LA1RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_417_10 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD0RF_1LE---_1RB0LE_1LA1LD_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD0LF_1RE---_1LB0RE_1RA1RD_1LF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_417_11 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RC_0LE0LD_1RF1LE_1RA0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LA0LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_417_12 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_1LE1RA_1RF0LE_0RC1LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_1RE1LA_1LF0RE_0LC1RB_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_417_13 : ~halts (TM_from_str "1RB0RG_0RC1RG_1RD---_0RE0LD_1LF1RA_1LD1RF_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1LD---_0LE0RD_1RF1LA_1RD1LF_1RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_417_14 : ~halts (TM_from_str "1RB0RG_1LC0LA_1LD1RC_1LE0LD_0RF0RB_1RB1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_1RD1LC_1RE0RD_0LF0LB_1LB1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_417_15 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB1LE_0RF---_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB1RE_0LF---_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_417_16 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB1RE_0LE1RF_1LE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB1LE_0RE1LF_1RE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_417_17 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LB1RE_---0LF_0RA1RF_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RB1LE_---0RF_0LA1LF_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_417_18 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LC_1RG0RF_1LG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RC_1LG0LF_1RG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_417_19 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LE_0RC1RF_0RA0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RE_0LC1LF_0LA0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_417_20 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1RG_---1RF_0RA0LF_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1LG_---1LF_0LA0RF_1LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_417_21 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LC_1LE0LE_0RA0RF_1RE0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1LD0RC_1RE0RE_0LA0LF_1LE0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_417_22 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_---0RF_0LD0RG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_---0LF_0RD0LG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_417_23 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_1RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_417_24 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RE0LD_0LC1RF_0RA---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LE0RD_0RC1LF_0LA---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
