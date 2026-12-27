(* BEC7_1661.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1661) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1661_00 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC0LD_1RA1LD_0RF0RG_1RB---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC0RD_1LA1RD_0LF0LG_1LB---_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1661_01 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC0LD_1RA1LD_0RF1RG_1RB1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC0RD_1LA1RD_0LF1LG_1LB1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1661_02 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1661_03 : ~halts (TM_from_str "1RB1RE_1LC1RA_---1LD_1RD1LB_0RA0RF_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_---1RD_1LD1RB_0LA0LF_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1661_04 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA0LC_1LA0RF_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA0RC_1RA0LF_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1661_05 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0LF_0RD0RG_1RE0RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0RF_0LD0LG_1LE0LB_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1661_06 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RB_0RE1RF_0LD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LB_0LE1LF_0RD1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1661_07 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_0LD1LA_1LD0RE_0RC0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_0RD1RA_1RD0LE_0LC0LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1661_08 : ~halts (TM_from_str "1RB1RE_1RC0RE_0RD0RG_1LA1RD_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LE_0LD0LG_1RA1LD_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1661_09 : ~halts (TM_from_str "1RB1RE_1RC1LF_0RD0RE_1LE---_0LB0RG_1LB0LE_1RA0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1661_10 : ~halts (TM_from_str "1RB1RF_0LC1RD_1LA1LC_0LE0RD_1RA0RA_1LG0LA_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1661_11 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RA0RD_1LE1RD_1LC0LE_0RB0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LG_1LA0LD_1RE1LD_1RC0RE_0LB0LB_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1661_12 : ~halts (TM_from_str "1RB1RF_0RC0LB_0LD1RE_1LB1RD_0RF0RA_1RD1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_0RD1LE_1RB1LD_0LF0LA_1LD1LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1661_13 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LA1RC_1RE1RD_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RD_1RA1LC_1LE1LD_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1661_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0LE---_1LC1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0RE---_1RC1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1661_15 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0RE1RF_0LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0LE1LF_0RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1661_16 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1LB1RE_0LC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1RB1LE_0RC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1661_17 : ~halts (TM_from_str "1RB1RF_1LC---_1RA1RD_1LE0RD_0LE1LC_0RG1RE_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LA1LD_1RE0LD_0RE1RC_0LG1LE_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1661_18 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC0LD_1RE1LD_1LF0RA_0RG1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC0RD_1LE1RD_1RF0LA_0LG1LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1661_19 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC1LD_1RE0LD_0RG1RA_0RC---_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC1RD_1LE0RD_0LG1LA_0LC---_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1661_20 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD0RD_1RE0LD_0RB1RG_1LE0RC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD0LD_1LE0RD_0LB1LG_1RE0LC_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1661_21 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RC_0LD0LE_1RA1RC_1LE1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0LC_0RD0RE_1LA1LC_1RE1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1661_22 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD0RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD0LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1661_23 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RC_0LD0LE_1RA1RC_---0RG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD0LC_0RD0RE_1LA1LC_---0LG_1RB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1661_24 : ~halts (TM_from_str "1RB1RF_1RC1LG_0RD0RG_0LE---_0LE0LA_1LE0RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RG_0LD0LG_0RE---_0RE0RA_1RE0LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
