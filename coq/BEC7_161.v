(* BEC7_161.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 161) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_161_00 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LB---_1RA1RE_1LF0RE_0LF0RG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RB---_1LA1LE_1RF0LE_0RF0LG_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_161_01 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LD1RF_1LE1RD_0RC0LE_0RG---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RD1LF_1RE1LD_0LC0RE_0LG---_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_161_02 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LA1RF_1LE0RD_0LE1LB_0RG---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LD_1RA1LF_1RE0LD_0RE1RB_0LG---_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_161_03 : ~halts (TM_from_str "1RB1RE_0LC0LB_0RE1RD_1LB1RD_1RC0RF_1RG---_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RB_0LE1LD_1RB1LD_1LC0LF_1LG---_1LD1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_161_04 : ~halts (TM_from_str "1RB1RE_0LC0RB_0RA1LD_1RA1LF_1RB1LE_1RA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_161_05 : ~halts (TM_from_str "1RB1RE_0LC0RB_0RE1LD_1RA1LF_1RB1LE_1RA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_161_06 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LE1LD_1LE0LB_1RF0LC_0RC0RA_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_161_07 : ~halts (TM_from_str "1RB1RE_0RC1RG_0LD---_1LE0RF_1RF0LE_0LG0RA_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LG_0RD---_1RE0LF_1LF0RE_0RG0LA_1LB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_161_08 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF0RG_0LE1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF0LG_0RE1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_161_09 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD1RC_1LE0LD_0RA1RC_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD1LC_1RE0RD_0LA1LC_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_161_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RE0LD_0LC1LB_1RF1LG_1RB1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LE0RD_0RC1RB_1LF1RG_1LB1LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_161_11 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RE_0RD0LF_0LG1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LE_0LD0RF_0RG1RE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_161_12 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RE_0RB1RC_1LF0RA_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LE_0LB1LC_1RF0LA_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_161_13 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LF_1RE0RA_1LF1RD_1LG0RF_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD1RF_1LE0LA_1RF1LD_1RG0LF_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_161_14 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RC_0LA1LD_0LF0LA_1LA1LG_1LE1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_161_15 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RC_0RB0LA_1LF---_1LA0LG_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_161_16 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD1RC_1LA0RC_1RB1LF_---0LG_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LA_1LD1LC_1RA0LC_1LB1RF_---0RG_0RF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G F [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_161_17 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD---_0LD1LA_1LD0RE_0RG1RC_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD---_0RD1RA_1RD0LE_0LG1LC_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_161_18 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1RC_0LD1LA_1LD0RE_0RC1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1LC_0RD1RA_1RD0LE_0LC1LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_161_19 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD---_0LA1RD_1LF0RE_0LF1LA_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD---_0RA1LD_1RF0LE_0RF1RA_0LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_161_20 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD0RB_0RE---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD0LB_0LE---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_161_21 : ~halts (TM_from_str "1RB1RF_0LB1RC_1RD---_1LE0RE_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB1LC_1LD---_1RE0LE_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_161_22 : ~halts (TM_from_str "1RB1RF_0LC0RF_1RA1RD_1LE0RD_0LE0LC_1LC1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LF_1LA1LD_1RE0LD_0RE0RC_1RC1LG_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_161_23 : ~halts (TM_from_str "1RB1RF_0LC1RD_0LC1LA_0RE0RG_1LC1RE_1LC0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LD_0RC1RA_0LE0LG_1RC1LE_1RC0LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_161_24 : ~halts (TM_from_str "1RB1RF_0LC1RD_0LC1LA_0RE0RG_1LC1RE_1LC0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LD_0RC1RA_0LE0LG_1RC1LE_1RC0LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
