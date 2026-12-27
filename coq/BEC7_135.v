(* BEC7_135.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 135) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_135_00 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LC1LD_1RA1LG_0RA1LF_1LC0RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_0RC1RD_1LA1RG_0LA1RF_1RC0LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_135_01 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD0LC_1RD0RA_0RG0RF_1LC1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_0RD0RC_1LD0LA_0LG0LF_1RC1RG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_135_02 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RB_0RF0RG_0LE1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LB_0LF0LG_0RE1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_135_03 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LD1RC_0RB0LD_0LD0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_1RD1LC_0LB0RD_0RD0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_135_04 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RG_1LA1RD_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LG_1RA1LD_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=01 d1=01 *)
Lemma bec7_135_05 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RB_0RF0LE_0LD1LC_0RA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD0LB_0LF0RE_0RD1RC_0LA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_135_06 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1RC_1LE0LD_0RA1RC_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD1LC_1RE0RD_0LA1LC_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_135_07 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD0RC_0LD0LE_0RA0LF_1RA1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD0LC_0RD0RE_0LA0RF_1LA1RE_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_135_08 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RC_0RB0LA_1LF0LE_1LG0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_135_09 : ~halts (TM_from_str "1RB1RE_1RC1RE_1RD0RG_1RE---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_1LD0LG_1LE---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_135_10 : ~halts (TM_from_str "1RB1RF_0LC---_1LF0LD_0LE1LB_1RA1LD_1RG1LC_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat C G A [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_135_11 : ~halts (TM_from_str "1RB1RF_0LC0LB_1LE0LD_1LB1LB_1LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_135_12 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RA1RD_1LE0RD_0LE1LC_1LA0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1LA1LD_1RE0LD_0RE1RC_1RA0LB_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_135_13 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RA1RD_1LE0RD_0LE1LC_0RB1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LB_1LA1LD_1RE0LD_0RE1RC_0LB1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_135_14 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RE0RD_1LA1RD_0LD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LC_1LE0LD_1RA1LD_0RD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_135_15 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RC_0LD0LE_1RE0RF_0LG1RA_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LC_0RD0RE_1LE0LF_0RG1LA_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_135_16 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_0RA0RF_1RD0RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_0LA0LF_1LD0LG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_135_17 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD---_1LB0RA_0LB0RA_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD---_1RB0LA_0RB0LA_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_135_18 : ~halts (TM_from_str "1RB1RF_0RC1RB_0RD---_1LE1RD_0LF0LE_0LG0RB_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_0LD---_1RE1LD_0RF0RE_0RG0LB_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_135_19 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD1RG_1LE1RD_0LE1LA_1LE0RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LC_0LD1LG_1RE1LD_0RE1RA_1RE0LF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_135_20 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD0RC_0LD0LE_1LF1LF_0RA1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD0LC_0RD0RE_1RF1RF_0LA1LC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_135_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LA0LD_1LE1LB_0RA1RG_1RB0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RA0RD_1RE1RB_0LA1LG_1LB0LE_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_135_22 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LD0LC_1RE1LE_0RA0RG_1RE---_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RD0RC_1LE1RE_0LA0LG_1LE---_0LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_135_23 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RD0LC_0LB1RE_1LD0RA_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0LD0RC_0RB1LE_1RD0LA_0RF0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_135_24 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1LD_1RE1RA_0RF1RE_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1LD1RD_1LE1LA_0LF1LE_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
